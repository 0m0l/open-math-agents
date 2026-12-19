import OMAStatements.S_mo_298471
import Mathlib
-- Credit: @pankajarm

namespace OMA.X262W3

open OMA.S_mo_298471

variable {K : Type}

theorem F_mul_zero (F : OrderedField K) (a : K) : F.mul a F.zero = F.zero := by
  have h := F.left_distrib a F.zero F.zero
  rw [F.zero_add] at h
  have := congrArg (F.add (F.neg (F.mul a F.zero))) h
  rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at this
  exact this.symm

theorem F_zero_ne_one (F : OrderedField K) : F.zero ≠ F.one := fun h => F.lt_irrefl F.zero (by
    have := F.zero_lt_one; rw [← h] at this; exact this)

def fld (F : OrderedField K) : Field K where
  add := F.add
  zero := F.zero
  neg := F.neg
  mul := F.mul
  one := F.one
  inv := F.inv
  natCast := ofNat F
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := fun a => show F.add a F.zero = a by rw [F.add_comm]; exact F.zero_add a
  add_comm := F.add_comm
  neg_add_cancel := F.add_left_neg
  nsmul := @nsmulRec K ⟨F.zero⟩ ⟨F.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec K ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec K ⟨F.zero⟩ ⟨F.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := fun a => show F.mul a F.one = a by rw [F.mul_comm]; exact F.one_mul a
  mul_comm := F.mul_comm
  left_distrib := F.left_distrib
  right_distrib := fun a b c => show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) by
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  zero_mul := fun a => show F.mul F.zero a = F.zero by rw [F.mul_comm]; exact F_mul_zero F a
  mul_zero := F_mul_zero F
  exists_pair_ne := ⟨F.zero, F.one, F_zero_ne_one F⟩
  mul_inv_cancel := F.mul_inv_cancel
  inv_zero := F.inv_zero
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

theorem cv_add (F : OrderedField K) (a b : K) : F.add a b = (letI := fld F; a + b) := rfl
theorem cv_mul (F : OrderedField K) (a b : K) : F.mul a b = (letI := fld F; a * b) := rfl
theorem cv_neg (F : OrderedField K) (a : K) : F.neg a = (letI := fld F; -a) := rfl
theorem cv_inv (F : OrderedField K) (a : K) : F.inv a = (letI := fld F; a⁻¹) := rfl
theorem cv_zero (F : OrderedField K) : F.zero = (letI := fld F; (0 : K)) := rfl
theorem cv_one (F : OrderedField K) : F.one = (letI := fld F; (1 : K)) := rfl
theorem cv_nat (F : OrderedField K) (n : Nat) : ofNat F n = (letI := fld F; (n : K)) := rfl

noncomputable def ord (F : OrderedField K) : LinearOrder K where
  le a b := F.lt a b ∨ a = b
  lt := F.lt
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with h | rfl
    · rcases hbc with h' | rfl
      · exact Or.inl (F.lt_trans _ _ _ h h')
      · exact Or.inl h
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with h | h
    · rcases hba with h' | h'
      · exact absurd (F.lt_trans _ _ _ h h') (F.lt_irrefl a)
      · exact h'.symm
    · exact h
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h' | rfl)
      · exact F.lt_irrefl a (F.lt_trans _ _ _ h h')
      · exact F.lt_irrefl _ h
    · rintro ⟨h1 | rfl, h2⟩
      · exact h1
      · exact absurd (Or.inr rfl) h2
  le_total a b := by
    rcases F.lt_total a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  toDecidableLE := fun _ _ => Classical.propDecidable _

theorem isOAM (F : OrderedField K) :
    letI := fld F; letI := ord F; IsOrderedAddMonoid K := by
  letI := fld F; letI := ord F
  refine ⟨fun a b h c => ?_, fun a b h c => ?_⟩
  · rcases h with h | rfl
    · left
      have := F.add_lt_add_left a b c h
      rw [F.add_comm c a, F.add_comm c b] at this
      exact this
    · exact Or.inr rfl
  · rcases h with h | rfl
    · exact Or.inl (F.add_lt_add_left a b c h)
    · exact Or.inr rfl

theorem isSOR (F : OrderedField K) :
    letI := fld F; letI := ord F; IsStrictOrderedRing K := by
  letI := fld F; letI := ord F
  haveI := isOAM F
  haveI : ZeroLEOneClass K := ⟨Or.inl F.zero_lt_one⟩
  exact IsStrictOrderedRing.of_mul_pos F.mul_pos

example (F : OrderedField K) (a b : K) (h : F.lt F.zero a) : F.lt F.zero (F.add (F.mul a a) (F.mul b b)) := by
  letI := fld F; letI := ord F; haveI := isSOR F
  simp only [cv_add, cv_mul, cv_zero] at *
  change 0 < a at h
  show (0:K) < _
  nlinarith [mul_pos h h, mul_self_nonneg b]

def ratF : OrderedField ℚ where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  lt := (· < ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  zero_lt_one := zero_lt_one
  mul_inv_cancel := fun a h => mul_inv_cancel₀ h
  inv_zero := inv_zero
  lt_irrefl := lt_irrefl
  lt_trans := fun _ _ _ => lt_trans
  lt_total := lt_trichotomy
  add_lt_add_left := fun a b c h => by simpa using h
  mul_pos := fun _ _ => mul_pos

section P1
variable {V : Type} {F : OrderedField K} (A : MetricCommAlgebra F V)

theorem ip_zero_left (w : V) : A.ip A.vzero w = F.zero := by
  have h := A.ip_add_left A.vzero A.vzero w
  rw [A.vzero_add] at h
  simp only [cv_add, cv_zero] at *
  letI := fld F
  linear_combination -h

theorem ip_neg_left (x w : V) : A.ip (A.vneg x) w = F.neg (A.ip x w) := by
  have h := A.ip_add_left (A.vneg x) x w
  rw [A.vadd_left_neg, ip_zero_left] at h
  simp only [cv_add, cv_zero, cv_neg] at *
  letI := fld F
  linear_combination -h

theorem ip_self_zero (x : V) (h : A.ip x x = F.zero) : x = A.vzero := by
  by_contra hx
  have := A.ip_self_pos x hx
  rw [h] at this
  exact F.lt_irrefl _ this

theorem p1a (u v z w : V) : algCurv A u v z w = F.neg (algCurv A v u z w) := by
  have s1 := A.ip_symm (A.pmul u z) (A.pmul v w)
  have s2 := A.ip_symm (A.pmul v z) (A.pmul u w)
  simp only [algCurv, cv_add, cv_neg] at *
  letI := fld F
  linear_combination s1 + s2

theorem p1b (u v z w : V) : algCurv A u v z w = F.neg (algCurv A u v w z) := by
  simp only [algCurv, cv_add, cv_neg] at *
  letI := fld F
  ring

theorem p1c (u v z w : V) : algCurv A u v z w = algCurv A z w u v := by
  have s1 := A.ip_symm (A.pmul u w) (A.pmul v z)
  have s2 := A.ip_symm (A.pmul u z) (A.pmul v w)
  simp only [algCurv, A.pmul_comm z v, A.pmul_comm w u, A.pmul_comm z u, A.pmul_comm w v]
  simp only [cv_add, cv_neg] at *
  letI := fld F
  linear_combination -s1

theorem p1d (u v z w : V) :
    F.add (F.add (algCurv A u v z w) (algCurv A v z u w)) (algCurv A z u v w) = F.zero := by
  have s1 := A.ip_symm (A.pmul u z) (A.pmul v w)
  have s2 := A.ip_symm (A.pmul u v) (A.pmul z w)
  have s3 := A.ip_symm (A.pmul v z) (A.pmul u w)
  simp only [algCurv, A.pmul_comm z u, A.pmul_comm v u, A.pmul_comm z v]
  simp only [cv_add, cv_neg, cv_zero] at *
  letI := fld F
  linear_combination s1 + s2 + s3

theorem p1e (hM : IsMetrizable A) (u v z w : V) :
    algCurv A u v z w = A.ip (algAssoc A u z v) w := by
  have h1 := hM (A.pmul u z) v w
  have h2 := hM (A.pmul v z) u w
  have s3 := A.ip_symm (A.pmul u w) (A.pmul v z)
  simp only [algCurv, algAssoc, A.ip_add_left, ip_neg_left]
  rw [A.pmul_comm u (A.pmul z v), A.pmul_comm z v]
  simp only [cv_add, cv_neg, cv_zero] at *
  letI := fld F
  linear_combination -h1 + h2 - s3

theorem p1f (hM : IsMetrizable A) :
    ((∀ u v z w : V, algCurv A u v z w = F.zero) ↔
       (∀ u v w : V, algAssoc A u v w = A.vzero)) := by
  constructor
  · intro h u v w
    apply ip_self_zero A
    rw [← p1e A hM u w v (algAssoc A u v w)]
    exact h _ _ _ _
  · intro h u v z w
    rw [p1e A hM, h, ip_zero_left]

end P1

theorem part1 : Part1CurvatureAlgebra := by
  refine ⟨⟨ℚ, ⟨ratF⟩⟩, fun K V F A => ⟨p1a A, p1b A, p1c A, p1d A, p1e A, p1f A, ?_⟩⟩
  intro hM u v
  exact p1e A hM u v v u

section VS
variable {V : Type} {F : OrderedField K}

def acg (S : VecSpace F V) : AddCommGroup V where
  add := S.vadd
  zero := S.vzero
  neg := S.vneg
  add_assoc := S.vadd_assoc
  zero_add := S.vzero_add
  add_zero := fun a => show S.vadd a S.vzero = a by rw [S.vadd_comm]; exact S.vzero_add a
  add_comm := S.vadd_comm
  neg_add_cancel := S.vadd_left_neg
  nsmul := @nsmulRec V ⟨S.vzero⟩ ⟨S.vadd⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec V ⟨S.vzero⟩ ⟨S.vadd⟩ ⟨S.vneg⟩ (@nsmulRec V ⟨S.vzero⟩ ⟨S.vadd⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem cvv_add (S : VecSpace F V) (u v : V) : S.vadd u v = (letI := acg S; u + v) := rfl
theorem cvv_neg (S : VecSpace F V) (u : V) : S.vneg u = (letI := acg S; -u) := rfl
theorem cvv_zero (S : VecSpace F V) : S.vzero = (letI := acg S; (0 : V)) := rfl

theorem vs_zero_smul (S : VecSpace F V) (x : V) : S.vsmul F.zero x = S.vzero := by
  have h := S.vadd_smul F.zero F.zero x
  rw [F.zero_add] at h
  letI := acg S
  simp only [cvv_add, cvv_zero] at *
  exact (left_eq_add.mp h)

theorem vs_smul_zero (S : VecSpace F V) (a : K) : S.vsmul a S.vzero = S.vzero := by
  have h := S.vsmul_add a S.vzero S.vzero
  rw [S.vzero_add] at h
  letI := acg S
  simp only [cvv_add, cvv_zero] at *
  exact (left_eq_add.mp h)

def modl (S : VecSpace F V) : letI := fld F; letI := acg S; Module K V :=
  letI := fld F; letI := acg S
  { smul := S.vsmul
    one_smul := S.vsmul_one
    mul_smul := S.vsmul_mul
    smul_zero := vs_smul_zero S
    smul_add := S.vsmul_add
    add_smul := S.vadd_smul
    zero_smul := vs_zero_smul S }

theorem cvv_smul (S : VecSpace F V) (a : K) (u : V) :
    S.vsmul a u = (letI := fld F; letI := acg S; letI := modl S; a • u) := rfl

end VS

theorem nat_pos (F : OrderedField K) (n : Nat) : F.lt F.zero (ofNat F (n + 1)) := by
  induction n with
  | zero => show F.lt F.zero (F.add F.zero F.one); rw [F.zero_add]; exact F.zero_lt_one
  | succ n ih =>
    show F.lt F.zero (F.add (ofNat F (n + 1)) F.one)
    have := F.add_lt_add_left _ _ (ofNat F (n + 1)) F.zero_lt_one
    rw [F.add_comm _ F.zero, F.zero_add] at this
    exact F.lt_trans _ _ _ ih this

theorem nat_ne (F : OrderedField K) (n : Nat) (h : 1 ≤ n) : (letI := fld F; (n : K) ≠ 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h'
  have := nat_pos F m
  rw [cv_nat, h'] at this
  exact F.lt_irrefl _ this

theorem part2 : Part2LefschetzAlgebra := by
  intro K H2 H4 F D
  letI := fld F; letI := acg D.VS2; letI := modl D.VS2
  have hn : (D.dim : K) ≠ 0 := nat_ne F D.dim (by have := D.hdim; omega)
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast nat_ne F 2 (by omega)
  have hc2 : ((D.dim - 2 : Nat) : K) = (D.dim : K) - 2 := by
    rw [Nat.cast_sub D.hdim]; norm_num
  have hc1 : ((D.dim - 1 : Nat) : K) = (D.dim : K) - 1 := by
    rw [Nat.cast_sub (by have := D.hdim; omega)]; norm_num
  have deg0 : D.lam2 D.omega = (D.dim : K) := D.sl2_deg0
  have deg2 : ∀ u, D.lam4 (D.cup D.omega u) = D.lam2 u • D.omega + ((D.dim : K) - 2) • u := by
    intro u; rw [← hc2]; exact D.sl2_deg2 u
  have Ladd : ∀ u v, D.lam2 (u + v) = D.lam2 u + D.lam2 v := D.lam2_add
  have Lsmul : ∀ (a : K) u, D.lam2 (a • u) = a * D.lam2 u := D.lam2_smul
  have L0 : D.lam2 0 = 0 := by
    have := Lsmul 0 0; rw [zero_smul] at this; rw [this, zero_mul]
  have Lneg : ∀ u, D.lam2 (-u) = - D.lam2 u := by
    intro u; have := Lsmul (-1) u; rw [neg_one_smul] at this; rw [this]; ring
  have Lsub : ∀ u v, D.lam2 (u - v) = D.lam2 u - D.lam2 v := by
    intro u v; rw [sub_eq_add_neg, Ladd, Lneg]; ring
  have KM : ∀ u v, kahlerMul D u v = (2 : K)⁻¹ • D.lam4 (D.cup u v) := fun u v => rfl
  have cupS : ∀ (a : K) u v, D.lam4 (D.cup (a • u) v) = a • D.lam4 (D.cup u v) := by
    intro a u v
    rw [show D.cup (a • u) v = D.VS4.vsmul a (D.cup u v) from D.cup_smul_left a u v]
    exact D.lam4_smul a _
  have homega : D.omega ≠ 0 := by
    intro h; rw [h, L0] at deg0; exact hn deg0.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    dsimp only
    simp only [IsPrimitive, cvv_add, cvv_neg, cvv_smul, cv_mul, cv_inv, cv_nat, cv_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [← sub_eq_add_neg, Lsub, Lsmul, deg0]; field_simp; ring
    · abel
    · intro b v0 hv0 hu
      have hb : b = (D.dim : K)⁻¹ * D.lam2 u := by
        rw [hu, Ladd, Lsmul, deg0, hv0, add_zero]; field_simp
      refine ⟨hb, ?_⟩
      rw [← hb, hu]; abel
  · show (2 : K)⁻¹ • D.lam4 (D.cup D.omega D.omega) = ((D.dim - 1 : Nat) : K) • D.omega
    rw [deg2, deg0, hc1, smul_add, smul_smul, smul_smul, ← add_smul]
    congr 1; field_simp; ring
  · intro u0 hu0
    show (2 : K)⁻¹ • D.lam4 (D.cup D.omega u0) = (((2 : Nat) : K)⁻¹ * ((D.dim - 2 : Nat) : K)) • u0
    rw [deg2, hc2, show D.lam2 u0 = 0 from hu0, zero_smul, zero_add, smul_smul]
    norm_num
  · rintro ⟨u0, hu0, hne⟩ c hc
    have e1 := hc u0
    have e2 := hc D.omega
    rw [cvv_smul, KM, cupS, deg2, show D.lam2 u0 = 0 from hu0, zero_smul, zero_add,
      smul_smul, smul_smul] at e1
    rw [cvv_smul, KM, cupS, deg2, deg0, ← add_smul, smul_smul, smul_smul] at e2
    have e1' : ((2 : K)⁻¹ * c * ((D.dim : K) - 2) - 1) • u0 = 0 := by
      rw [sub_smul, one_smul, e1, sub_self]
    have e2' : ((2 : K)⁻¹ * c * ((D.dim : K) + ((D.dim : K) - 2)) - 1) • D.omega = 0 := by
      rw [sub_smul, one_smul, e2, sub_self]
    rw [smul_eq_zero] at e1' e2'
    have f1 := e1'.resolve_right hne
    have f2 := e2'.resolve_right homega
    have hc0 : c = 0 := by
      have h22 : (2:K) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
      have : c * (D.dim : K) = 0 := by linear_combination 2 * f2 - 2 * f1 - (c * D.dim) * h22
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hn
    rw [hc0] at f1
    simp at f1
  · rintro hall ⟨u0, hu0, hne⟩ ⟨e, he⟩
    obtain ⟨c, hcv⟩ := hall e u0
    rw [he u0] at hcv
    have : D.lam2 u0 = c * D.dim := by rw [hcv, cvv_smul, Lsmul, deg0]
    rw [show D.lam2 u0 = 0 from hu0] at this
    have hc : c = 0 := by
      rcases mul_eq_zero.mp this.symm with h | h
      · exact h
      · exact absurd h hn
    rw [hcv, hc, cvv_smul, zero_smul] at hne
    exact hne rfl

theorem ofFinSum_eq (F : OrderedField K) : ∀ (n : Nat) (f : Fin n → K),
    ofFinSum F f = (letI := fld F; ∑ i, f i)
  | 0, f => by letI := fld F; simp [ofFinSum]; rfl
  | n + 1, f => by
    letI := fld F
    rw [Fin.sum_univ_succ, ← ofFinSum_eq F n]
    rfl

theorem finDot_eq (F : OrderedField K) {k : Nat} (x y : Fin k → K) :
    finDot F x y = (letI := fld F; ∑ i, x i * y i) := ofFinSum_eq F k _

def vsK (F : OrderedField K) : VecSpace F K :=
  letI := fld F
  { vzero := 0
    vadd := (· + ·)
    vneg := (- ·)
    vsmul := (· * ·)
    vadd_assoc := add_assoc
    vadd_comm := add_comm
    vzero_add := zero_add
    vadd_left_neg := neg_add_cancel
    vsmul_one := one_mul
    vsmul_mul := mul_assoc
    vsmul_add := mul_add
    vadd_smul := add_mul }

def surfVS (F : OrderedField K) (k : Nat) : VecSpace F (SurfaceH2 K k) :=
  letI := fld F
  { vzero := 0
    vadd := (· + ·)
    vneg := (- ·)
    vsmul := fun a u => a • u
    vadd_assoc := add_assoc
    vadd_comm := add_comm
    vzero_add := zero_add
    vadd_left_neg := neg_add_cancel
    vsmul_one := one_smul K
    vsmul_mul := mul_smul
    vsmul_add := smul_add
    vadd_smul := add_smul }

theorem cup_eq (F : OrderedField K) {k : Nat} (u v : SurfaceH2 K k) :
    surfaceCup F u v = (letI := fld F; u.1 * v.1 + -∑ i, u.2 i * v.2 i) := by
  simp only [surfaceCup, finDot_eq]; rfl

theorem sip_eq (F : OrderedField K) {k : Nat} (u v : SurfaceH2 K k) :
    surfaceIP F u v = (letI := fld F; u.1 * v.1 + ∑ i, u.2 i * v.2 i) := by
  simp only [surfaceIP, finDot_eq]; rfl

def surfD (F : OrderedField K) (k : Nat) : KahlerH11Data F (SurfaceH2 K k) K where
  dim := 2
  hdim := le_refl 2
  VS2 := surfVS F k
  VS4 := vsK F
  cup := surfaceCup F
  cup_comm := by
    intro u v; letI := fld F; rw [cup_eq, cup_eq]; simp only [mul_comm]
  cup_add_left := by
    intro u v w; letI := fld F; rw [cup_eq, cup_eq, cup_eq]
    show _ = (_ : K) + _
    simp only [surfVS, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  cup_smul_left := by
    intro a u v; letI := fld F; rw [cup_eq, cup_eq]
    show _ = (_ : K) * _
    simp only [surfVS, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum]
    ring
  omega := (F.one, fun _ => F.zero)
  lam2 := fun u => F.mul (ofNat F 2) u.1
  lam2_add := by
    intro u v; letI := fld F; show (2:K) * (u.1 + v.1) = 2 * u.1 + 2 * v.1; ring
  lam2_smul := by
    intro a u; letI := fld F; show ((2:Nat):K) * (a * u.1) = a * (((2:Nat):K) * u.1); ring
  lam4 := fun c => (F.mul (ofNat F 2) c, fun _ => F.zero)
  lam4_add := by
    intro x y; letI := fld F
    show ((((2:Nat):K) * (x + y)), fun _ => (0:K)) = ((((2:Nat):K) * x), fun _ => (0:K)) + ((((2:Nat):K) * y), fun _ => (0:K))
    ext <;> simp; ring
  lam4_smul := by
    intro a x; letI := fld F
    show ((((2:Nat):K) * (a * x)), fun _ => (0:K)) = a • ((((2:Nat):K) * x), fun _ => (0:K))
    ext <;> simp; ring
  sl2_deg0 := by
    letI := fld F; show ((2:Nat):K) * 1 = ((2:Nat):K); ring
  sl2_deg2 := by
    intro u; letI := fld F
    rw [cup_eq]
    show ((((2:Nat):K) * (1 * u.1 + -∑ i, (0:K) * u.2 i)), fun _ => (0:K)) =
      (((2:Nat):K) * u.1) • ((1:K), fun _ => (0:K)) + ((0:Nat):K) • u
    ext <;> simp

theorem km_surf (F : OrderedField K) (k : Nat) : kahlerMul (surfD F k) = surfaceMul F := by
  funext u v
  letI := fld F
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast nat_ne F 2 (by omega)
  show ((2:Nat):K)⁻¹ • ((((2:Nat):K) * surfaceCup F u v), fun _ => (0:K)) =
    (surfaceCup F u v, fun _ => (0:K))
  ext <;> simp [h2]

theorem sq_sum_pos (F : OrderedField K) {k : Nat} (u : SurfaceH2 K k) (hu : u ≠ (surfVS F k).vzero) :
    F.lt F.zero (letI := fld F; u.1 * u.1 + ∑ i, u.2 i * u.2 i) := by
  letI := fld F; letI := ord F; haveI := isSOR F
  show (0:K) < _
  by_cases h1 : u.1 = 0
  · have : u.2 ≠ 0 := by
      intro h; apply hu; exact Prod.ext h1 h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp this
    have : 0 < ∑ i, u.2 i * u.2 i :=
      Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j, Finset.mem_univ _, mul_self_pos.mpr hj⟩
    nlinarith [mul_self_nonneg u.1]
  · have := mul_self_pos.mpr h1
    have : 0 ≤ ∑ i, u.2 i * u.2 i := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    linarith

def surfA (F : OrderedField K) (k : Nat) : MetricCommAlgebra F (SurfaceH2 K k) :=
  { surfVS F k with
    ip := surfaceIP F
    pmul := surfaceMul F
    ip_symm := by
      intro u v; letI := fld F; rw [sip_eq, sip_eq]; simp only [mul_comm]
    ip_add_left := by
      intro u v w; letI := fld F; rw [sip_eq, sip_eq, sip_eq]
      show _ = (_ : K) + _
      simp only [surfVS, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    ip_smul_left := by
      intro a u v; letI := fld F; rw [sip_eq, sip_eq]
      show _ = (_ : K) * _
      simp only [surfVS, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      ring
    ip_self_pos := by
      intro u hu; rw [sip_eq]; exact sq_sum_pos F u hu
    pmul_comm := by
      intro u v; simp only [surfaceMul]; rw [show surfaceCup F u v = surfaceCup F v u from (surfD F k).cup_comm u v]
    pmul_add_left := by
      intro u v w
      have hc : surfaceCup F ((surfVS F k).vadd u v) w =
        (vsK F).vadd (surfaceCup F u w) (surfaceCup F v w) := (surfD F k).cup_add_left u v w
      letI := fld F
      simp only [surfaceMul, cv_zero]
      rw [hc]
      show _ = (_, _) + (_, _)
      ext <;> simp <;> rfl
    pmul_smul_left := by
      intro a u v
      have hc : surfaceCup F ((surfVS F k).vsmul a u) v =
        (vsK F).vsmul a (surfaceCup F u v) := (surfD F k).cup_smul_left a u v
      letI := fld F
      simp only [surfaceMul, cv_zero]
      rw [hc]
      show _ = a • (_, _)
      ext <;> simp <;> rfl }

section P3
variable (F : OrderedField K) (k : Nat)

theorem sa_vadd (x y : SurfaceH2 K k) : (surfA F k).vadd x y = (letI := fld F; x + y) := rfl
theorem sa_vneg (x : SurfaceH2 K k) : (surfA F k).vneg x = (letI := fld F; -x) := rfl
theorem sa_vzero : (surfA F k).vzero = (letI := fld F; (0 : SurfaceH2 K k)) := rfl
theorem sa_pmul (u v : SurfaceH2 K k) : (surfA F k).pmul u v =
    (letI := fld F; (u.1 * v.1 + -∑ i, u.2 i * v.2 i, (0 : Fin k → K))) := by
  show surfaceMul F u v = _
  simp only [surfaceMul, cup_eq]; rfl
theorem sa_ip (u v : SurfaceH2 K k) : (surfA F k).ip u v =
    (letI := fld F; u.1 * v.1 + ∑ i, u.2 i * v.2 i) := sip_eq F u v
theorem sd_omega : (surfD F k).omega = (letI := fld F; ((1 : K), (0 : Fin k → K))) := rfl
theorem sd_lam2 (u : SurfaceH2 K k) : (surfD F k).lam2 u = (letI := fld F; (2 : K) * u.1) := by
  letI := fld F; show ((2 : Nat) : K) * u.1 = _; norm_num

theorem dsum (hk : 1 ≤ k) : (letI := fld F; ∑ i : Fin k, (if (i : Nat) = 0 then (1 : K) else 0) = 1) := by
  letI := fld F
  rw [Finset.sum_eq_single ⟨0, hk⟩]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (Fin.ext h)
  · simp

end P3

theorem part3 : Part3SurfaceClassification := by
  intro K F k
  refine ⟨surfD F k, surfA F k, rfl, rfl, rfl, rfl, rfl, (km_surf F k).symm, rfl, ?_, ?_, ?_⟩
  · intro hk
    subst hk
    letI := fld F
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v w
      simp only [algAssoc, sa_vadd, sa_vneg, sa_pmul, sa_vzero]
      ext
      · simp; ring
      · exact Fin.elim0 ‹_›
    · intro u
      simp only [sa_pmul, sd_omega]
      ext
      · simp
      · exact Fin.elim0 ‹_›
    · intro u v w
      simp only [sa_pmul, sa_ip]
      simp; ring
    · have hM : IsMetrizable (surfA F 0) := by
        intro u v w
        simp only [sa_pmul, sa_ip]
        simp; ring
      refine (p1f (surfA F 0) hM).mpr ?_
      intro u v w
      simp only [algAssoc, sa_vadd, sa_vneg, sa_pmul, sa_vzero]
      ext
      · simp; ring
      · exact Fin.elim0 ‹_›
  · intro hk
    have hd := dsum F k hk
    letI := fld F
    have hd2 : (∑ x : Fin k, if (x : Nat) = 0 then (if (x : Nat) = 0 then (1 : K) else 0) else 0) = 1 := by
      refine Eq.trans ?_ hd; congr 1; funext x; split_ifs <;> rfl
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := congrArg Prod.fst h
      simp only [algAssoc, sa_vadd, sa_vneg, sa_pmul, sa_vzero, sd_omega, surfacePrimBasis,
        cv_zero, cv_one] at this
      simp [hd2] at this
    · rintro ⟨e, he⟩
      have := congrArg (fun p => p.2 ⟨0, hk⟩) (he (surfacePrimBasis F ⟨0, hk⟩))
      simp only [sa_pmul, surfacePrimBasis, cv_zero, cv_one] at this
      simp at this
    · simp only [algCurv, sa_ip, sa_pmul, sd_omega, surfacePrimBasis, cv_zero, cv_one, cv_add,
        cv_neg]
      simp [hd2]
  · intro u0 v0 hu hv hip
    letI := fld F
    have h2 : (2 : K) ≠ 0 := by exact_mod_cast nat_ne F 2 (by omega)
    simp only [IsPrimitive, sd_lam2, cv_zero] at hu hv
    have hu1 : u0.1 = 0 := by simpa [h2] using hu
    have hv1 : v0.1 = 0 := by simpa [h2] using hv
    simp only [sa_ip, cv_zero] at hip
    rw [hu1, hv1] at hip
    simp at hip
    have hip' : ∑ i, v0.2 i * u0.2 i = 0 := by simpa [mul_comm] using hip
    simp only [algCurv, sa_ip, sa_pmul, cv_add, cv_neg, cv_mul, hu1, hv1, hip, hip']
    simp

section P4
variable (F : OrderedField K)

theorem f3 {f g : Fin 3 → K} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

def tVS : VecSpace F (ThreefoldH K) :=
  letI := fld F
  { vzero := 0
    vadd := (· + ·)
    vneg := (- ·)
    vsmul := fun a u => a • u
    vadd_assoc := add_assoc
    vadd_comm := add_comm
    vzero_add := zero_add
    vadd_left_neg := neg_add_cancel
    vsmul_one := one_smul K
    vsmul_mul := mul_smul
    vsmul_add := smul_add
    vadd_smul := add_smul }

theorem tvs_add (u v : ThreefoldH K) (i : Fin 3) : (tVS F).vadd u v i = (letI := fld F; u i + v i) := rfl
theorem tvs_smul (a : K) (u : ThreefoldH K) (i : Fin 3) :
    (tVS F).vsmul a u i = (letI := fld F; a * u i) := rfl
theorem tvs_neg (u : ThreefoldH K) (i : Fin 3) : (tVS F).vneg u i = (letI := fld F; - u i) := rfl
theorem tvs_zero (i : Fin 3) : (tVS F).vzero i = (letI := fld F; (0 : K)) := rfl

def tlam2 (t u : ThreefoldH K) : K :=
  letI := fld F; u 0 * (t 0)⁻¹ + u 1 * (t 1)⁻¹ + u 2 * (t 2)⁻¹

def tlam4 (t y : ThreefoldH K) : ThreefoldH K :=
  letI := fld F
  ![y 1 * (t 2)⁻¹ + y 2 * (t 1)⁻¹, y 0 * (t 2)⁻¹ + y 2 * (t 0)⁻¹, y 0 * (t 1)⁻¹ + y 1 * (t 0)⁻¹]

theorem tc0 (x y : ThreefoldH K) : threefoldCup F x y 0 = (letI := fld F; x 1 * y 2 + x 2 * y 1) := rfl
theorem tc1 (x y : ThreefoldH K) : threefoldCup F x y 1 = (letI := fld F; x 2 * y 0 + x 0 * y 2) := rfl
theorem tc2 (x y : ThreefoldH K) : threefoldCup F x y 2 = (letI := fld F; x 0 * y 1 + x 1 * y 0) := rfl

theorem tl0 (t y : ThreefoldH K) : tlam4 F t y 0 = (letI := fld F; y 1 * (t 2)⁻¹ + y 2 * (t 1)⁻¹) := rfl
theorem tl1 (t y : ThreefoldH K) : tlam4 F t y 1 = (letI := fld F; y 0 * (t 2)⁻¹ + y 2 * (t 0)⁻¹) := rfl
theorem tl2 (t y : ThreefoldH K) : tlam4 F t y 2 = (letI := fld F; y 0 * (t 1)⁻¹ + y 1 * (t 0)⁻¹) := rfl

def tD (t : ThreefoldH K) (ht : letI := fld F; ∀ i, t i ≠ 0) :
    KahlerH11Data F (ThreefoldH K) (ThreefoldH K) where
  dim := 3
  hdim := by norm_num
  VS2 := tVS F
  VS4 := tVS F
  cup := threefoldCup F
  cup_comm := by
    intro u v; letI := fld F
    apply f3 <;> simp only [tc0, tc1, tc2] <;> ring
  cup_add_left := by
    intro u v w; letI := fld F
    apply f3 <;> simp only [tc0, tc1, tc2, tvs_add] <;> ring
  cup_smul_left := by
    intro a u v; letI := fld F
    apply f3 <;> simp only [tc0, tc1, tc2, tvs_smul] <;> ring
  omega := t
  lam2 := tlam2 F t
  lam2_add := by
    intro u v; letI := fld F
    simp only [tlam2, tvs_add, cv_add]; ring
  lam2_smul := by
    intro a u; letI := fld F
    simp only [tlam2, tvs_smul, cv_mul]; ring
  lam4 := tlam4 F t
  lam4_add := by
    intro x y; letI := fld F
    apply f3 <;> simp only [tl0, tl1, tl2, tvs_add] <;> ring
  lam4_smul := by
    intro a x; letI := fld F
    apply f3 <;> simp only [tl0, tl1, tl2, tvs_smul] <;> ring
  sl2_deg0 := by
    letI := fld F
    have h0 := ht 0; have h1 := ht 1; have h2 := ht 2
    simp only [tlam2, cv_nat]
    field_simp; norm_num
  sl2_deg2 := by
    intro u; letI := fld F
    have h0 := ht 0; have h1 := ht 1; have h2 := ht 2
    apply f3 <;> simp only [tl0, tl1, tl2, tc0, tc1, tc2, tvs_add, tvs_smul, tlam2, cv_nat] <;>
      field_simp <;> ring

theorem km_comm {H2 H4 : Type} (D : KahlerH11Data F H2 H4) (u v : H2) :
    kahlerMul D u v = kahlerMul D v u := by
  simp only [kahlerMul, D.cup_comm u v]

theorem km_add {H2 H4 : Type} (D : KahlerH11Data F H2 H4) (u v w : H2) :
    kahlerMul D (D.VS2.vadd u v) w = D.VS2.vadd (kahlerMul D u w) (kahlerMul D v w) := by
  simp only [kahlerMul, D.cup_add_left, D.lam4_add, D.VS2.vsmul_add]

theorem km_smul {H2 H4 : Type} (D : KahlerH11Data F H2 H4) (a : K) (u v : H2) :
    kahlerMul D (D.VS2.vsmul a u) v = D.VS2.vsmul a (kahlerMul D u v) := by
  simp only [kahlerMul]
  rw [D.cup_smul_left, D.lam4_smul, ← D.VS2.vsmul_mul, ← D.VS2.vsmul_mul, F.mul_comm]

theorem tip_eq (t x y : ThreefoldH K) : threefoldIP F t x y = (letI := fld F;
    (t 0)⁻¹ * x 0 * ((t 0)⁻¹ * y 0) + (t 1)⁻¹ * x 1 * ((t 1)⁻¹ * y 1) +
      (t 2)⁻¹ * x 2 * ((t 2)⁻¹ * y 2)) := by
  simp only [threefoldIP, ofFinSum_eq]
  letI := fld F
  rw [Fin.sum_univ_three]; rfl

def tA (t : ThreefoldH K) (ht : letI := fld F; ∀ i, t i ≠ 0) : MetricCommAlgebra F (ThreefoldH K) :=
  { tVS F with
    ip := threefoldIP F t
    pmul := kahlerMul (tD F t ht)
    ip_symm := by
      intro u v; letI := fld F; rw [tip_eq, tip_eq]; ring
    ip_add_left := by
      intro u v w; letI := fld F; rw [tip_eq, tip_eq, tip_eq]
      simp only [tvs_add, cv_add]; ring
    ip_smul_left := by
      intro a u v; letI := fld F; rw [tip_eq, tip_eq]
      simp only [tvs_smul, cv_mul]; ring
    ip_self_pos := by
      intro u hu
      letI := fld F; letI := ord F; haveI := isSOR F
      rw [tip_eq]
      show (0 : K) < _
      have hne : ∃ i, u i ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact hu (funext hc)
      have q : ∀ i, 0 ≤ (t i)⁻¹ * u i * ((t i)⁻¹ * u i) := fun i => mul_self_nonneg _
      have qp : ∀ i, u i ≠ 0 → 0 < (t i)⁻¹ * u i * ((t i)⁻¹ * u i) := fun i h =>
        mul_self_pos.mpr (mul_ne_zero (inv_ne_zero (ht i)) h)
      obtain ⟨i, hi⟩ := hne
      fin_cases i
      · have := qp 0 hi; linarith [q 1, q 2]
      · have := qp 1 hi; linarith [q 0, q 2]
      · have := qp 2 hi; linarith [q 0, q 1]
    pmul_comm := km_comm F (tD F t ht)
    pmul_add_left := km_add F (tD F t ht)
    pmul_smul_left := km_smul F (tD F t ht) }

theorem km0 (t : ThreefoldH K) (ht : letI := fld F; ∀ i, t i ≠ 0) (u v : ThreefoldH K) :
    kahlerMul (tD F t ht) u v 0 = (letI := fld F;
      2⁻¹ * ((u 2 * v 0 + u 0 * v 2) * (t 2)⁻¹ + (u 0 * v 1 + u 1 * v 0) * (t 1)⁻¹)) := by
  letI := fld F
  show (ofNat F 2)⁻¹ * _ = _
  rw [cv_nat, Nat.cast_ofNat]; rfl
theorem km1 (t : ThreefoldH K) (ht : letI := fld F; ∀ i, t i ≠ 0) (u v : ThreefoldH K) :
    kahlerMul (tD F t ht) u v 1 = (letI := fld F;
      2⁻¹ * ((u 1 * v 2 + u 2 * v 1) * (t 2)⁻¹ + (u 0 * v 1 + u 1 * v 0) * (t 0)⁻¹)) := by
  letI := fld F
  show (ofNat F 2)⁻¹ * _ = _
  rw [cv_nat, Nat.cast_ofNat]; rfl
theorem km2 (t : ThreefoldH K) (ht : letI := fld F; ∀ i, t i ≠ 0) (u v : ThreefoldH K) :
    kahlerMul (tD F t ht) u v 2 = (letI := fld F;
      2⁻¹ * ((u 1 * v 2 + u 2 * v 1) * (t 1)⁻¹ + (u 2 * v 0 + u 0 * v 2) * (t 0)⁻¹)) := by
  letI := fld F
  show (ofNat F 2)⁻¹ * _ = _
  rw [cv_nat, Nat.cast_ofNat]; rfl

end P4

section P4b
variable (F : OrderedField K) (t : ThreefoldH K) (ht : letI := fld F; ∀ i, t i ≠ 0)

theorem ta_add (u v : ThreefoldH K) (i : Fin 3) : (tA F t ht).vadd u v i = (letI := fld F; u i + v i) := rfl
theorem ta_neg (u : ThreefoldH K) (i : Fin 3) : (tA F t ht).vneg u i = (letI := fld F; - u i) := rfl
theorem ta_zero (i : Fin 3) : (tA F t ht).vzero i = (letI := fld F; (0 : K)) := rfl
theorem ta_pmul : (tA F t ht).pmul = kahlerMul (tD F t ht) := rfl
theorem ta_ip : (tA F t ht).ip = threefoldIP F t := rfl

end P4b

theorem part4 : Part4ThreefoldProduct := by
  intro K F t htpos
  letI := fld F
  have ht : ∀ i, t i ≠ 0 := fun i h => by
    have := htpos i; rw [h] at this; exact F.lt_irrefl _ this
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have hone : ∀ i, (fun _ : Fin 3 => F.one) i ≠ 0 := fun i => one_ne_zero
  have two : (2 : K) ≠ 0 := by exact_mod_cast nat_ne F 2 (by omega)
  have four : (4 : K) ≠ 0 := by exact_mod_cast nat_ne F 4 (by omega)
  refine ⟨tD F t ht, tA F t ht, tD F (fun _ => F.one) hone, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, ?_, ?_, ?_, ?_⟩
  · intro b0 b1
    have hb0 : b0 = ![t 0, 0, 0] := by funext i; fin_cases i <;> rfl
    have hb1 : b1 = ![0, t 1, 0] := by funext i; fin_cases i <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp only [algAssoc, ta_add, ta_neg, ta_zero, ta_pmul, km0, km1, km2, hb0, hb1] at this
      simp at this
      field_simp at this
      simp_all
    · rintro ⟨e, he⟩
      have e0 := congrFun (he ![1, 0, 0]) 0
      have e1 := congrFun (he ![1, 0, 0]) 1
      have e2 := congrFun (he ![1, 0, 0]) 2
      simp only [ta_pmul, km0, km1, km2] at e0 e1 e2
      simp at e0 e1 e2
      simp_all
    · simp only [algCurv, ta_ip, tip_eq, ta_pmul, km0, km1, km2, hb0, hb1, cv_add, cv_neg, cv_inv,
        cv_nat]
      simp
      field_simp
      ring
  · intro u v
    apply f3 <;> simp only [threefoldRescale, km0, km1, km2, cv_mul, cv_one] <;> simp <;>
      field_simp <;> ring
  · intro lam _ Dlam _ _ hc hl4 hs u v
    simp only [kahlerMul]
    rw [hc, hl4, hs, ← (tD F t ht).VS2.vsmul_mul, ← (tD F t ht).VS2.vsmul_mul, F.mul_comm]
    rfl
  · intro p1 p2
    have hp1 : p1 = ![t 0, -t 1, 0] := by funext i; fin_cases i <;> rfl
    have hp2 : p2 = ![t 0, t 1, -(2 * t 2)] := by
      funext i; fin_cases i
      · rfl
      · rfl
      · show F.neg (F.mul (ofNat F 2) (t 2)) = _
        rw [cv_neg, cv_mul, cv_nat]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · show tlam2 F t p1 = F.zero
      simp only [tlam2, hp1, cv_zero]
      simp
      field_simp
      ring
    · show tlam2 F t p2 = F.zero
      simp only [tlam2, hp2, cv_zero]
      simp
      field_simp
      ring
    · rw [ta_ip, tip_eq, hp1, hp2, cv_zero]
      simp
      field_simp
      ring
    · simp only [algCurv, ta_ip, tip_eq, ta_pmul, km0, km1, km2, hp1, hp2, cv_add, cv_neg, cv_zero]
      simp
      field_simp
      ring

end OMA.X262W3

theorem OMA.solution : type_of% @OMA.S_mo_298471.main :=
  ⟨OMA.X262W3.part1, OMA.X262W3.part2, OMA.X262W3.part3, OMA.X262W3.part4⟩
