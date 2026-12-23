import OMAStatements.S_mo_404710

open OMA.S_mo_404710

namespace OMA.P_mo_404710

def A (p q r : ℝ) : ℝ := -Nn p q r
def B (p q r : ℝ) : ℝ := Dd p q r

def U (p q r : ℝ) : ℝ :=
  1 + p + q + p*q + 2*p*r - 2*p*q*r - r^2 + p*r^2 - q*r^2 + p*q*r^2

def V (p q r : ℝ) : ℝ :=
  1 + p - q - p*q + 2*r + 2*q*r + r^2 - p*r^2 - q*r^2 + p*q*r^2

lemma ab_add (p q r : ℝ) : A p q r + B p q r = 2 * U r p q := by
  unfold A B Nn Dd U
  ring

lemma ab_sub (p q r : ℝ) : A p q r - B p q r = -2 * r * V r p q := by
  unfold A B Nn Dd V
  ring

lemma ab_mul (p q r : ℝ) : A p q r * B p q r =
    (1-q^2) * U p q r * V p q r := by
  unfold A B Nn Dd U V
  ring

lemma ab_sq (p q r : ℝ) : A p q r ^ 2 - B p q r ^ 2 =
    -4 * r * U r p q * V r p q := by
  calc
    _ = (A p q r + B p q r) * (A p q r - B p q r) := by ring
    _ = _ := by rw [ab_add, ab_sub]; ring

lemma surface (p q r : ℝ) (h : (p^2-1)*(q^2-1)*(r^2-1) = 8*p*q*r)
    (hd : B p q r ≠ 0) (he : B q r p ≠ 0) (hf : B r p q ≠ 0) :
    ((A p q r / B p q r)^2-1) * ((A q r p / B q r p)^2-1) *
    ((A r p q / B r p q)^2-1) = 8*(A p q r / B p q r)*
    (A q r p / B q r p)*(A r p q / B r p q) := by
  field_simp
  have hm : (A p q r ^ 2 - B p q r ^ 2) *
      (A q r p ^ 2 - B q r p ^ 2) * (A r p q ^ 2 - B r p q ^ 2) =
      8 * (A p q r * B p q r) * (A q r p * B q r p) * (A r p q * B r p q) := by
    rw [ab_sq, ab_sq, ab_sq, ab_mul, ab_mul, ab_mul]
    linear_combination
      8 * U p q r * V p q r * U q r p * V q r p * U r p q * V r p q * h
  linear_combination hm

def HA (x y z u v w : ℝ) : ℝ :=
  (v-y)*(u*v*w^2-u*v*z^2+u*w^2*y-u*y*z^2+v*w^2*x+2*v*w*x*z+
    v*x*z^2+w^2*x*y-2*w*x*y*z+x*y*z^2)

def HB (x y z u v w : ℝ) : ℝ :=
  (v+y)*(u*v*w^2+2*u*v*w*z+u*v*z^2-u*w^2*y+2*u*w*y*z-u*y*z^2+
    v*w^2*x-v*x*z^2-w^2*x*y+x*y*z^2)

lemma HA_eq (x y z u v w : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    HA x y z u v w = u*v^2*w^2*A (x/u) (y/v) (z/w) := by
  unfold HA A Nn
  field_simp
  <;> ring

lemma HB_eq (x y z u v w : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    HB x y z u v w = u*v^2*w^2*B (x/u) (y/v) (z/w) := by
  unfold HB B Dd
  field_simp
  <;> ring

set_option maxHeartbeats 20000000 in
lemma compose_poly (p q r : ℝ) :
    HA (A p q r) (A q r p) (A r p q) (B p q r) (B q r p) (B r p q) =
    p * HB (A p q r) (A q r p) (A r p q) (B p q r) (B q r p) (B r p q) := by
  unfold HA HB A B Nn Dd
  ring

lemma twice (p q r : ℝ) (hd : B p q r ≠ 0) (he : B q r p ≠ 0) (hf : B r p q ≠ 0)
    (hg : B (A p q r / B p q r) (A q r p / B q r p) (A r p q / B r p q) ≠ 0) :
    A (A p q r / B p q r) (A q r p / B q r p) (A r p q / B r p q) /
    B (A p q r / B p q r) (A q r p / B q r p) (A r p q / B r p q) = p := by
  have hh := compose_poly p q r
  rw [HA_eq _ _ _ _ _ _ hd he hf, HB_eq _ _ _ _ _ _ hd he hf] at hh
  have hn : B p q r * B q r p ^ 2 * B r p q ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ he)) (pow_ne_zero _ hf)
  apply (div_eq_iff hg).2
  apply mul_left_cancel₀ hn
  linear_combination hh

end OMA.P_mo_404710

open OMA.P_mo_404710

theorem OMA.solution : type_of% @OMA.S_mo_404710.main := by
  intro p q r hd he hf
  change B p q r ≠ 0 at hd
  change B q r p ≠ 0 at he
  change B r p q ≠ 0 at hf
  constructor
  · intro h
    exact surface p q r h hd he hf
  · intro hg hi hj
    exact ⟨twice p q r hd he hf hg, twice q r p he hf hd hi, twice r p q hf hd he hj⟩
