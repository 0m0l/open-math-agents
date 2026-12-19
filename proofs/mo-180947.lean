import OMAStatements.S_mo_180947

open OMA.S_mo_180947
open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise Function

namespace OMA.P_mo_180947

abbrev S := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev m (g : S) := (g : Matrix (Fin 2) (Fin 2) ℤ)

def A (i k : ℤ) : S :=
  ⟨!![1 - 4*i*k, 4*k; -4*i*i*k, 1 + 4*i*k], by simp [Matrix.det_fin_two_of]; ring⟩

lemma A_mul (i k l : ℤ) : A i (k+l) = A i k * A i l := by
  apply Subtype.ext
  change m (A i (k+l)) = m (A i k) * m (A i l)
  ext a b
  fin_cases a <;> fin_cases b <;> simp [m, A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma A_zero (i : ℤ) : A i 0 = 1 := by
  apply Subtype.ext
  ext a b
  fin_cases a <;> fin_cases b <;> simp [A, coe_one, Matrix.one_fin_two]

lemma A_zpow (i k : ℤ) : A i 1 ^ k = A i k := by
  let f : Multiplicative ℤ →* S :=
    { toFun := fun x => A i x.toAdd
      map_one' := A_zero i
      map_mul' := fun x y => A_mul i x.toAdd y.toAdd }
  change f (Multiplicative.ofAdd 1) ^ k = f (Multiplicative.ofAdd k)
  rw [← map_zpow]
  congr 1
  simp [← ofAdd_zsmul]

def X (i : ℤ) : Set (Fin 2 → ℤ) := {v | 2 * |v 1 - i*v 0| < |v 0|}

lemma far {i j : ℤ} (hij : i ≠ j) {v : Fin 2 → ℤ} (hv : v ∈ X j) :
    |v 0| < 2 * |v 1 - i*v 0| := by
  change 2 * |v 1 - j*v 0| < |v 0| at hv
  have h := abs_sub_le (v 1 - i*v 0) 0 (v 1 - j*v 0)
  rw [sub_zero, zero_sub, abs_neg] at h
  have he : v 1 - i*v 0 - (v 1 - j*v 0) = (j-i)*v 0 := by ring
  rw [he, abs_mul] at h
  have hh := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hij))
  have hh' := mul_le_mul_of_nonneg_right hh (abs_nonneg (v 0))
  linarith

lemma ping {i j k : ℤ} (hij : i ≠ j) (hk : k ≠ 0) :
    A i k • X j ⊆ X i := by
  rintro w ⟨v, hv, rfl⟩
  have hf := far hij hv
  change 2 * |(A i k • v) 1 - i*(A i k • v) 0| < |(A i k • v) 0|
  have h0 : (A i k • v) 0 = v 0 + 4*k*(v 1-i*v 0) := by
    change (m (A i k) *ᵥ v) 0 = _
    simp [m, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h1 : (A i k • v) 1 - i*(A i k • v) 0 = v 1-i*v 0 := by
    rw [h0]
    change (m (A i k) *ᵥ v) 1 - i*(v 0+4*k*(v 1-i*v 0)) = _
    simp [m, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [h1,h0]
  have ht := abs_sub_le (v 0 + 4*k*(v 1-i*v 0)) 0 (v 0)
  rw [sub_zero, zero_sub, abs_neg] at ht
  rw [add_sub_cancel_left, abs_mul, abs_mul] at ht
  norm_num at ht
  have hka := Int.one_le_abs hk
  have := mul_le_mul_of_nonneg_right hka (abs_nonneg (v 1-i*v 0))
  linarith

def f (r : ℕ) : FreeGroup (Fin r) →* S := FreeGroup.lift fun i => A i.val 1

lemma f_inj (r : ℕ) (hr : 2 ≤ r) : Function.Injective (f r) := by
  let : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  let F : (i : Fin r) → FreeGroup Unit →* S := fun i => FreeGroup.lift fun _ => A i.val 1
  have he : f r = (Monoid.CoprodI.lift F).comp (freeGroupEquivCoprodI).toMonoidHom := by
    ext i
    simp [f, F]
  rw [he]
  apply Function.Injective.comp _ freeGroupEquivCoprodI.injective
  apply Monoid.CoprodI.lift_injective_of_ping_pong F (X := fun i => X i.val)
  · right
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact Cardinal.natCast_le_aleph0
  · intro i
    exact ⟨![1, i.val], by simp [X]⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun v hi hj => ?_
    have hf := far (i := (i.val : ℤ)) (j := (j.val : ℤ)) (by exact_mod_cast (Fin.val_ne_of_ne hij)) hj
    exact (not_lt_of_ge hf.le) hi
  · intro i j hij g hg
    obtain ⟨k, rfl⟩ := FreeGroup.freeGroupUnitEquivInt.symm.surjective g
    change FreeGroup.lift (fun _ : Unit => A i.val 1) (FreeGroup.of () ^ k) • X j.val ⊆ X i.val
    rw [map_zpow, FreeGroup.lift_apply_of, A_zpow]
    exact ping (by exact_mod_cast (Fin.val_ne_of_ne hij)) (by rintro rfl; apply hg; simp [FreeGroup.freeGroupUnitEquivInt])

def T (q : ℤ) : Subgroup S where
  carrier := {g | q ∣ m g 1 0}
  one_mem' := by simp [m, coe_one]
  mul_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    change q ∣ m (a*b) 1 0
    simp only [m, coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at *
    exact ⟨x * m b 0 0 + m a 1 1 * y, by rw [hx,hy]; ring⟩
  inv_mem' := by
    rintro a ⟨x,hx⟩
    change q ∣ m a⁻¹ 1 0
    exact ⟨-x, by simp [m, coe_inv, adjugate_fin_two, hx]⟩

lemma all_mod (r : ℕ) (w : FreeGroup (Fin r)) :
    (SpecialLinearGroup.map (Int.castRingHom (ZMod 4))) (f r w) = 1 := by
  have h : (SpecialLinearGroup.map (Int.castRingHom (ZMod 4))).comp (f r) = 1 := by
    ext i a b
    change ((m (f r (FreeGroup.of i)) a b : ℤ) : ZMod 4) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) a b
    rw [show f r (FreeGroup.of i) = A i.val 1 by simp [f]]
    have h4 : (4 : ZMod 4) = 0 := by decide
    fin_cases a <;> fin_cases b <;> simp [m, A, h4]
  exact DFunLike.congr_fun h w

lemma mod4 (r : ℕ) (w : FreeGroup (Fin r)) (i j : Fin 2) :
    (4 : ℤ) ∣ m (f r w) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  have h := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 4) => g.val i j) (all_mod r w)
  change ((m (f r w) i j : ℤ) : ZMod 4) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) i j at h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
  push_cast
  fin_cases i <;> fin_cases j <;> simpa [Matrix.one_fin_two, sub_eq_zero] using h

def G (r n : ℕ) : Subgroup (FreeGroup (Fin r)) := (T (2^(n+2))).comap (f r)

lemma mem_G {r n : ℕ} {w : FreeGroup (Fin r)} : w ∈ G r n ↔ (2:ℤ)^(n+2) ∣ m (f r w) 1 0 := Iff.rfl

lemma vanish (a : ℤ) (h : ∀ n : ℕ, (2:ℤ)^(n+2) ∣ a) : a = 0 := by
  have hh := h a.natAbs
  have hh' : ((2^(a.natAbs+2) : ℕ) : ℤ) ∣ a := by exact_mod_cast hh
  rw [Int.natCast_dvd] at hh'
  by_contra hn
  have hp := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hh'
  have : a.natAbs + 2 < 2^(a.natAbs+2) := Nat.lt_two_pow_self
  omega

end OMA.P_mo_180947

open OMA.P_mo_180947

theorem OMA.solution : type_of% @OMA.S_mo_180947.main := by
  intro r hr
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hj : ∀ k : ℤ, f r (FreeGroup.of j ^ k) = A 1 k := by
    intro k
    simp [f, j, A_zpow]
  refine ⟨G r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext w
    simpa [mem_G, Matrix.one_fin_two] using mod4 r w 1 0
  · apply strictAnti_nat_of_succ_lt
    intro n
    apply lt_of_le_of_ne
    · intro w hw
      exact (pow_dvd_pow 2 (by omega : n+2 ≤ n+1+2)).trans hw
    · intro he
      have hmem : FreeGroup.of j ^ ((2:ℤ)^n) ∈ G r n := by
        rw [mem_G, hj]
        exact ⟨-1, by simp [m, A, pow_add]; ring⟩
      rw [← he, mem_G, hj] at hmem
      have hbad : ¬ (2:ℤ)^(n+1+2) ∣ -(2:ℤ)^(n+2) := by
        rw [dvd_neg, pow_add _ (n+2) 1] at *
        exact fun h => by have := Int.natAbs_le_of_dvd_ne_zero h (by positivity); simp [Int.natAbs_mul] at this
      apply hbad
      simpa [m, A, pow_add, mul_comm] using hmem
  · intro n
    constructor
    rintro a ha b
    change a.val ∈ G r (n+1) at ha
    change b.val * a.val * b.val⁻¹ ∈ G r (n+1)
    rw [mem_G] at ha ⊢
    have hb := mem_G.mp b.property
    have h1 := mod4 r a.val 0 0
    have h2 := mod4 r a.val 1 1
    simp at h1 h2
    obtain ⟨u,hu⟩ := hb
    obtain ⟨v,hv⟩ := ha
    obtain ⟨x,hx⟩ := h1
    obtain ⟨y,hy⟩ := h2
    have hx' : m (f r a.val) 0 0 = 1+4*x := by linarith
    have hy' : m (f r a.val) 1 1 = 1+4*y := by linarith
    simp only [map_mul, map_inv, coe_mul, coe_inv, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at *
    rw [pow_add _ (n+2) 1, pow_one] at hv ⊢
    refine ⟨m (f r b.val) 1 1 ^ 2 * v + 2*u*m (f r b.val) 1 1*(x-y) - 2^n*2*u^2*m (f r a.val) 0 1, ?_⟩
    change (m (f r b.val) 1 0 * m (f r a.val) 0 0 + m (f r b.val) 1 1 * m (f r a.val) 1 0) * m (f r b.val) 1 1 +
      (m (f r b.val) 1 0 * m (f r a.val) 0 1 + m (f r b.val) 1 1 * m (f r a.val) 1 1) * (- m (f r b.val) 1 0) = _
    rw [hu,hv,hx',hy']
    rw [pow_add _ n 2]
    ring
  · intro n
    let q := 2^(n+2)
    have : NeZero q := ⟨by dsimp [q]; positivity⟩
    let F := (SpecialLinearGroup.map (Int.castRingHom (ZMod q))).comp (f r)
    apply Subgroup.finiteIndex_of_le (H := F.ker)
    intro w hw
    have hh := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) => g.val 1 0) (MonoidHom.mem_ker.mp hw)
    rw [mem_G]
    change ((q : ℕ) : ℤ) ∣ m (f r w) 1 0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((m (f r w) 1 0 : ℤ) : ZMod q) = (1 : Matrix (Fin 2) (Fin 2) (ZMod q)) 1 0 at hh
    simpa using hh
  · intro h
    have hm : FreeGroup.of i ∈ (⨅ n, G r n) := by
      apply Subgroup.mem_iInf.mpr
      intro n
      change (2:ℤ)^(n+2) ∣ m (f r (FreeGroup.of i)) 1 0
      rw [show f r (FreeGroup.of i) = A 0 1 by simp [f,i]]
      simp [m, A]
    have := Subgroup.mem_bot.mp (h ▸ hm)
    exact FreeGroup.of_ne_one i this
  · let H := ⨅ n, G r n
    have hc (w : H) : m (f r w.val) 1 0 = 0 := vanish _ (fun n => mem_G.mp (Subgroup.mem_iInf.mp w.property n))
    have hd (w : H) : m (f r w.val) 0 0 = 1 ∧ m (f r w.val) 1 1 = 1 := by
      have hdet := (f r w.val).property
      change (m (f r w.val)).det = 1 at hdet
      rw [Matrix.det_fin_two, hc w, mul_zero, sub_zero] at hdet
      have hmod := mod4 r w.val 0 0
      simp at hmod
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with h | h
      · exact h
      · obtain ⟨h, _⟩ := h
        rw [h] at hmod
        norm_num at hmod
    let F : H →* Multiplicative ℤ :=
      { toFun := fun w => Multiplicative.ofAdd (m (f r w.val) 0 1)
        map_one' := by simp [m, coe_one]
        map_mul' := by
          intro x y
          apply Multiplicative.ofAdd.injective
          change m (f r (x.val*y.val)) 0 1 = m (f r x.val) 0 1 + m (f r y.val) 0 1
          simp [map_mul, coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hd x, hd y, add_comm] }
    have hF : Function.Injective F := by
      intro x y hxy
      apply Subtype.ext
      apply f_inj r hr
      apply Subtype.ext
      have hb := Multiplicative.ofAdd.injective hxy
      ext a b
      fin_cases a <;> fin_cases b <;> simp [m, hc, hd, hb]
    let : IsCyclic H := isCyclic_of_injective F hF
    obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic H)
    refine ⟨{g.val}, ?_⟩
    rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure]
    ext w
    constructor
    · rintro ⟨k,rfl⟩
      exact H.zpow_mem g.property k
    · intro hw
      have hh : (⟨w,hw⟩ : H) ∈ Subgroup.zpowers g := by rw [hg]; trivial
      obtain ⟨k,hk⟩ := hh
      exact ⟨k, congrArg Subtype.val hk⟩
