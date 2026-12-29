import OrderedLayers.Gaussian
import OrderedLayers.Decay
import OrderedLayers.Primitive

/-!
# From rational axial Gaussian data to analytic evidence

The ray coordinate ranges over [0,1]. A label gives its peak extinction,
centre, and positive standard deviation in this coordinate. The peak is
not an isolated opacity. Neither Gaussian mass nor foreground radiance
is taken as an input. The two nested integrals are ordinary real integrals.
-/

namespace OrderedLayers.Gaussian
open Set Packet

structure Profile where
  peak : ℚ
  mu : ℚ
  sigma : ℚ
  peak_pos : 0 < peak
  sigma_pos : 0 < sigma

namespace Profile

variable (g : Profile)
noncomputable def shape : Shape := ⟨g.mu,g.sigma,by exact_mod_cast g.sigma_pos⟩
noncomputable def field (x : ℝ) := (g.peak:ℝ) * bell g.shape x

theorem pos (x : ℝ) : 0 < g.field x :=
  mul_pos (by exact_mod_cast g.peak_pos) (bell_pos _ _)

def square : Packet :=
  let d := (Packet.var.add (Packet.const (-g.mu))).mul (Packet.const (1/g.sigma))
  (d.mul d).mul (Packet.const (1/2))

def density : Packet := (Packet.const g.peak).mul g.square.decay

theorem cert_square : g.square.Cert (fun x => ((x-g.shape.μ)/g.shape.s)^2 / 2) := by
  have h := (cert_var.add (cert_const (-g.mu))).mul (cert_const (1/g.sigma))
  have hh := (h.mul h).mul (cert_const (1/2))
  unfold square shape
  simpa only [id_eq, Rat.cast_div,Rat.cast_inv,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg,
    sub_eq_add_neg,pow_two,div_eq_mul_inv,one_mul] using hh

theorem cert_density : g.density.Cert g.field := by
  have h := g.cert_square.decay (fun x _ => by positivity)
  change g.density.Cert (fun x => g.field x)
  simpa only [density,field,bell,neg_div] using (cert_const g.peak).mul h

theorem cont : Continuous g.field := g.cert_density.cont

theorem mass : 0 < depth g.field 0 1 :=
  intervalIntegral.intervalIntegral_pos_of_pos (g.cont.intervalIntegrable _ _) g.pos zero_lt_one

end Profile

structure Input (I K : Type) where
  profile : I → Profile
  color : I → K → ℚ
  unit : ∀ i k, color i k ∈ Icc (0:ℚ) 1

namespace Input
variable {I K : Type} (p : Input I K)
noncomputable def ray : Ray I K where
  density i := (p.profile i).field
  color i k := p.color i k
  cont i := (p.profile i).cont
  pos i x := ((p.profile i).pos x).le
  unit i k := real_unit (p.unit i k)

def pass (i : I) : Packet := (p.profile i).density.primitive.decay

theorem cert_pass (i : I) :
    (p.pass i).Cert (fun x => p.ray.transAt 0 x i) :=
  (p.profile i).cert_density.primitive.decay
    (fun _ hx => depth_nonneg (p.ray.pos i) hx.1)

variable [Fintype I]

def total : Packet := Packet.sum Finset.univ (fun i => (p.profile i).density)

def source (k : K) : Packet :=
  Packet.sum Finset.univ (fun i => (p.profile i).density.mul (Packet.const (p.color i k)))

def foreground (k : K) : Packet := (p.total.primitive.decay.mul (p.source k)).primitive

theorem cert_total : p.total.Cert (p.ray.total Finset.univ) :=
  cert_sum (fun i _ => (p.profile i).cert_density)

theorem cert_source (k : K) : (p.source k).Cert (p.ray.source Finset.univ k) :=
  cert_sum (fun i _ => (p.profile i).cert_density.mul (cert_const (p.color i k)))

theorem cert_foreground (k : K) :
    (p.foreground k).Cert (fun x => p.ray.target Finset.univ 0 x k) :=
  ((p.cert_total.primitive.decay
    (fun _ hx => depth_nonneg (p.ray.total_pos Finset.univ) hx.1)).mul
      (p.cert_source k)).primitive

end Input
end OrderedLayers.Gaussian

