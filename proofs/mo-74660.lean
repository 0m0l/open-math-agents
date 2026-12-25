import OMAStatements.S_mo_74660
import Mathlib

namespace OMA_H_S
open OMA.S_mo_74660 Matrix

def E (i j : Fin 16) : Matrix (Fin 16) (Fin 16) ℝ := Matrix.single i j 1

/- invariance under unit-like operators -/
lemma single_of (W : Submodule ℝ (Fin 15 → ℝ)) (v : Fin 15 → ℝ) (hv : v ∈ W) (j : Fin 15) (hj : v j ≠ 0)
    (h : Pi.single j (v j) ∈ W) : Pi.single j (1:ℝ) ∈ W := by
  have := W.smul_mem (v j)⁻¹ h
  rwa [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hj] at this

lemma top_of (W : Submodule ℝ (Fin 15 → ℝ)) (h : ∀ j, Pi.single j (1:ℝ) ∈ W) : W = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have : v = ∑ j, v j • Pi.single j (1:ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this]
  exact W.sum_mem fun j _ => W.smul_mem _ (h j)

lemma qa_single (a b : Fin 15) (v : Fin 15 → ℝ) :
    quotAction (E a.succ b.succ) v = Pi.single a (v b) := by
  funext i
  unfold quotAction E
  by_cases h : i = a
  · subst h
    simp [Matrix.single_apply, Fin.succ_inj]
  · have h' : ¬ a = i := fun e => h e.symm
    simp [Matrix.single_apply, Fin.succ_inj, h, h']

lemma qa_sub (A B : Matrix (Fin 16) (Fin 16) ℝ) (v) :
    quotAction (A - B) v = quotAction A v - quotAction B v := by
  funext i
  simp [quotAction, sub_mul, Finset.sum_sub_distrib]

lemma so_irr (W : Submodule ℝ (Fin 15 → ℝ)) (hW : IsInvSub (rayStab (soR 16)) W) : W = ⊥ ∨ W = ⊤ := by
  by_cases h0 : W = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv0
  have mem : ∀ a b : Fin 15, E a.succ b.succ - E b.succ a.succ ∈ rayStab (soR 16) := by
    intro a b
    refine ⟨?_, ?_⟩
    · show (E a.succ b.succ - E b.succ a.succ).transpose = -(E a.succ b.succ - E b.succ a.succ)
      simp [E, Matrix.transpose_sub, Matrix.transpose_single]
    · intro i _
      simp [E, Matrix.single_apply, Fin.succ_ne_zero]
  have act : ∀ a b : Fin 15, ∀ u ∈ W, Pi.single a (u b) - Pi.single b (u a) ∈ W := by
    intro a b u hu
    have := hW _ (mem a b) u hu
    rwa [qa_sub, qa_single, qa_single] at this
  have step : ∀ a b c : Fin 15, a ≠ b → c ≠ a → c ≠ b → ∀ u ∈ W, Pi.single c (u b) ∈ W := by
    intro a b c hab hca hcb u hu
    have h1 := act a b u hu
    have h2 := act c a _ h1
    have e1 : (Pi.single a (u b) - Pi.single b (u a) : Fin 15 → ℝ) a = u b := by
      simp [hab]
    have e2 : (Pi.single a (u b) - Pi.single b (u a) : Fin 15 → ℝ) c = 0 := by
      simp [hca, hcb]
    rw [e1, e2] at h2
    simpa using h2
  have all : ∀ c, c ≠ k → Pi.single c (1:ℝ) ∈ W := by
    intro c hc
    have ex : ∀ k c : Fin 15, ∃ a : Fin 15, a ≠ k ∧ a ≠ c := by decide
    obtain ⟨a, ha⟩ := ex k c
    have := W.smul_mem (v k)⁻¹ (step a k c ha.1 (Ne.symm ha.2) hc v hv)
    rwa [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hk] at this
  refine top_of W fun j => ?_
  by_cases hj : j = k
  · subst hj
    obtain ⟨c, hc⟩ := exists_ne j
    have := act j c _ (all c hc)
    simpa [hc, hc.symm] using this
  · exact all j hj

lemma sl_irr (W : Submodule ℝ (Fin 15 → ℝ)) (hW : IsInvSub (rayStab (slR 16)) W) : W = ⊥ ∨ W = ⊤ := by
  by_cases h0 : W = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv0
  have mem : ∀ a b : Fin 15, a ≠ b → E a.succ b.succ ∈ rayStab (slR 16) := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · show Matrix.trace (E a.succ b.succ) = 0
      exact Matrix.trace_single_eq_of_ne _ _ _ (fun h => hab (Fin.succ_inj.1 h))
    · intro i _
      simp [E, Matrix.single_apply, Fin.succ_ne_zero]
  have all : ∀ c, c ≠ k → Pi.single c (1:ℝ) ∈ W := by
    intro c hc
    have := hW _ (mem c k hc) v hv
    rw [qa_single] at this
    have := W.smul_mem (v k)⁻¹ this
    rwa [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hk] at this
  refine top_of W fun j => ?_
  by_cases hj : j = k
  · subst hj
    obtain ⟨c, hc⟩ := exists_ne j
    have := hW _ (mem j c hc.symm) _ (all c hc)
    rw [qa_single] at this
    simpa using this
  · exact all j hj

def J := sympJ16

/- sp: element J * S with S symmetric -/
def σ (i : Fin 16) : Fin 16 := if h : i.1 < 8 then ⟨i.1+8, by omega⟩ else ⟨i.1-8, by omega⟩
def ε (i : Fin 16) : ℝ := if i.1 < 8 then 1 else -1

lemma J_eq (i j : Fin 16) : sympJ16 i j = if j = σ i then ε i else 0 := by
  revert i j
  intro i j
  unfold sympJ16 σ ε
  fin_cases i <;> fin_cases j <;> simp

def M (a b : Fin 16) : Matrix (Fin 16) (Fin 16) ℝ := sympJ16 * (E a b + E b a)

lemma JT : sympJ16.transpose = -sympJ16 := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, sympJ16, Matrix.of_apply]
  split_ifs <;> first | omega | simp

lemma JJ : sympJ16 * sympJ16 = -1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [J_eq, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.neg_apply, Matrix.one_apply]
  unfold σ ε
  fin_cases i <;> fin_cases j <;> simp

lemma M_sp (a b : Fin 16) : M a b ∈ sp16R := by
  show (M a b).transpose * sympJ16 + sympJ16 * M a b = 0
  have hS : (E a b + E b a).transpose = E a b + E b a := by
    simp [E, Matrix.transpose_single, add_comm]
  unfold M
  rw [Matrix.transpose_mul, hS, JT, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc sympJ16, JJ]
  simp

lemma M_apply (a b i j : Fin 16) : M a b i j = ε i * ((if a = σ i ∧ b = j then 1 else 0) + (if b = σ i ∧ a = j then 1 else 0)) := by
  unfold M
  rw [Matrix.mul_apply]
  simp only [J_eq, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [E, Matrix.single_apply]

lemma M_ray (a b : Fin 16) (ha : a ≠ 0) (hb : b ≠ 0) : M a b ∈ rayStab sp16R := by
  refine ⟨M_sp a b, fun i _ => ?_⟩
  simp [M_apply, ha, hb]

lemma M_eq (a b : Fin 16) : M a b = ε (σ a) • E (σ a) b + ε (σ b) • E (σ b) a := by
  have key : ∀ a i : Fin 16, (a = σ i) ↔ (σ a = i) := by
    unfold σ; decide
  ext i j
  rw [M_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, E, Matrix.single_apply, key, smul_eq_mul, mul_add]
  congr 1
  · by_cases h : σ a = i ∧ b = j
    · rw [if_pos h, h.1]
    · simp [h]
  · by_cases h : σ b = i ∧ a = j
    · rw [if_pos h, h.1]
    · simp [h]

lemma qa_add (A B : Matrix (Fin 16) (Fin 16) ℝ) (v) :
    quotAction (A + B) v = quotAction A v + quotAction B v := by
  funext i
  simp [quotAction, add_mul, Finset.sum_add_distrib]
lemma qa_smul (c : ℝ) (A : Matrix (Fin 16) (Fin 16) ℝ) (v) :
    quotAction (c • A) v = c • quotAction A v := by
  funext i
  simp [quotAction, mul_assoc, Finset.mul_sum]

lemma sp_irr (W : Submodule ℝ (Fin 15 → ℝ)) (hW : IsInvSub (rayStab sp16R) W) :
    W = ⊥ ∨ W = contactH14 ∨ W = ⊤ := by
  by_cases h0 : W = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv0
  -- τ on Fin 15, away from 7
  have tau : ∀ a : Fin 15, a ≠ 7 → ∃ a' : Fin 15, a' ≠ 7 ∧ σ a.succ = a'.succ ∧ σ a'.succ = a.succ := by
    unfold σ; decide
  have s7 : σ (7 : Fin 15).succ = 0 := by decide
  have eps : ∀ i, ε i ≠ 0 := by
    intro i; unfold ε; split_ifs <;> norm_num
  have norm1 : ∀ (c : ℝ) (j : Fin 15), c ≠ 0 → Pi.single j c ∈ W → Pi.single j (1:ℝ) ∈ W := by
    intro c j hc h
    have := W.smul_mem c⁻¹ h
    rwa [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hc] at this
  have gen : ∀ a b : Fin 15, ∀ u ∈ W, quotAction (M a.succ b.succ) u ∈ W := fun a b u hu =>
    hW _ (M_ray _ _ (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)) u hu
  have self : ∀ a a' : Fin 15, σ a.succ = a'.succ → ∀ u ∈ W, u a ≠ 0 → Pi.single a' (1:ℝ) ∈ W := by
    intro a a' h u hu hua
    have := gen a a u hu
    rw [M_eq, qa_add, qa_smul, h, qa_single, ← two_smul ℝ, smul_smul, ← Pi.single_smul] at this
    exact norm1 _ _ (mul_ne_zero (mul_ne_zero two_ne_zero (eps _)) hua) this
  -- some basis vector other than 7
  have start : ∃ p : Fin 15, p ≠ 7 ∧ Pi.single p (1:ℝ) ∈ W := by
    by_cases h : ∃ a : Fin 15, a ≠ 7 ∧ v a ≠ 0
    · obtain ⟨a, ha, hva⟩ := h
      obtain ⟨a', ha', h1, _⟩ := tau a ha
      exact ⟨a', ha', self a a' h1 v hv hva⟩
    · push Not at h
      have hk7 : k = 7 := by
        by_contra hc; exact hk (h k hc)
      subst hk7
      refine ⟨0, by decide, ?_⟩
      obtain ⟨a', ha', h1, h2⟩ := tau 0 (by decide)
      have := gen a' 7 v hv
      rw [M_eq, qa_add, qa_smul, qa_smul, h2, s7] at this
      have z : quotAction (E 0 a'.succ) v = 0 := by
        funext i
        simp [quotAction, E, Matrix.single_apply, (Fin.succ_ne_zero i).symm]
      rw [qa_single, z, smul_zero, add_zero, ← Pi.single_smul] at this
      exact norm1 _ _ (mul_ne_zero (eps _) hk) this
  obtain ⟨p, hp, hpW⟩ := start
  have all : ∀ c : Fin 15, c ≠ 7 → Pi.single c (1:ℝ) ∈ W := by
    intro c hc
    obtain ⟨p', hp', h1, h2⟩ := tau p hp
    have hp'W : Pi.single p' (1:ℝ) ∈ W := self p p' h1 _ hpW (by simp)
    obtain ⟨c', hc', h3, h4⟩ := tau c hc
    by_cases hcp : c = p
    · rw [hcp]; exact hpW
    by_cases hcp' : c = p'
    · rw [hcp']; exact hp'W
    have := gen c' p _ hpW
    rw [M_eq, qa_add, qa_smul, qa_smul, h4, h1, qa_single, qa_single] at this
    have z : (Pi.single p (1:ℝ) : Fin 15 → ℝ) c' = 0 := by
      have : c' ≠ p := by
        intro e
        rw [e] at h3
        have inj : Function.Injective σ := by unfold σ; decide
        exact hcp' (Fin.succ_inj.1 (inj (h3.trans h2.symm)))
      simp [this]
    rw [z, Pi.single_eq_same, Pi.single_zero, smul_zero, add_zero, ← Pi.single_smul] at this
    exact norm1 _ _ (by simpa using eps _) this
  have le : contactH14 ≤ W := by
    intro u hu
    have hu7 : u 7 = 0 := hu
    rw [← Finset.univ_sum_single u]
    refine W.sum_mem fun j _ => ?_
    by_cases hj : j = 7
    · rw [hj, hu7, Pi.single_zero]; exact W.zero_mem
    · have := W.smul_mem (u j) (all j hj)
      rwa [← Pi.single_smul, smul_eq_mul, mul_one] at this
  by_cases h : W ≤ contactH14
  · exact Or.inl (le_antisymm h le)
  right
  obtain ⟨u, hu, hu7⟩ := SetLike.not_le_iff_exists.1 h
  have hu7' : u 7 ≠ 0 := hu7
  refine top_of W fun j => ?_
  by_cases hj : j = 7
  · subst hj
    have h1 : u - Pi.single 7 (u 7) ∈ W := le (by show (u - Pi.single 7 (u 7) : Fin 15 → ℝ) 7 = 0; simp)
    have := W.sub_mem hu h1
    rw [sub_sub_cancel] at this
    exact norm1 _ _ hu7' this
  · exact all j hj

lemma sp_inv : IsInvSub (rayStab sp16R) contactH14 := by
  intro A hA v hv
  have hv7 : v 7 = 0 := hv
  show quotAction A v 7 = 0
  unfold quotAction
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = 7
  · rw [hj, hv7, mul_zero]
  have h : A.transpose * sympJ16 + sympJ16 * A = 0 := hA.1
  have h' := congrFun (congrFun h 0) j.succ
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at h'
  have e1 : ∑ x, A.transpose 0 x * sympJ16 x j.succ = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x = 0
    · subst hx
      have : sympJ16 0 j.succ = 0 := by
        rw [J_eq, if_neg]
        intro e
        apply hj
        apply Fin.succ_inj.1
        rw [e]; decide
      rw [this, mul_zero]
    · rw [Matrix.transpose_apply, hA.2 x hx, zero_mul]
  have e2 : ∑ x, sympJ16 0 x * A x j.succ = A (7 : Fin 15).succ j.succ := by
    have : σ 0 = (7 : Fin 15).succ := by decide
    simp [J_eq, this, ε]
  rw [e1, e2, zero_add] at h'
  have : A (7 : Fin 15).succ j.succ = 0 := h'
  rw [this, zero_mul]

lemma fr (S : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) {ι : Type*} [Fintype ι]
    (L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (idx : ι → Fin n × Fin n)
    (g : (ι → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (hg : ∀ x, g x ∈ S)
    (h1 : ∀ A ∈ S, g (fun p => L A (idx p).1 (idx p).2) = A) (h2 : ∀ x p, L (g x) (idx p).1 (idx p).2 = x p) :
    Module.finrank ℝ S = Fintype.card ι := by
  let e : S ≃ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun A p => L A.1 (idx p).1 (idx p).2
      map_add' := fun a b => by funext p; simp
      map_smul' := fun c a => by funext p; simp
      invFun := fun x => ⟨g x, hg x⟩
      left_inv := fun A => Subtype.ext (h1 A.1 A.2)
      right_inv := fun x => funext (h2 x) }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]

set_option maxRecDepth 100000 in
lemma so_dim (n : ℕ) : Module.finrank ℝ (soR n) = Fintype.card {p : Fin n × Fin n // p.1 < p.2} := by
  refine fr (soR n) LinearMap.id Subtype.val
    { toFun := fun x => Matrix.of fun i j => if h : i < j then x ⟨(i,j), h⟩ else if h' : j < i then -x ⟨(j,i), h'⟩ else 0
      map_add' := fun x y => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    ?_ ?_ ?_
  · intro x
    show Matrix.transpose _ = -_
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt_of_gt h]
    · subst h; simp
    · simp [h, not_lt_of_gt h]
  · intro A hA
    have hA' : A.transpose = -A := hA
    have s : ∀ i j, A j i = -A i j := fun i j => by
      have := congrFun (congrFun hA' i) j; simpa using this
    ext i j
    simp only [LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · subst h
      have := s i i
      simp; linarith
    · simp [h, not_lt_of_gt h, s j i]
  · intro x ⟨⟨i, j⟩, h⟩
    simp only [LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rw [dif_pos (show i < j from h)]

set_option maxRecDepth 100000 in
lemma soStab_dim : Module.finrank ℝ (rayStab (soR 16)) = Fintype.card {p : Fin 16 × Fin 16 // p.1 < p.2 ∧ p.1 ≠ 0} := by
  refine fr (rayStab (soR 16)) LinearMap.id Subtype.val
    { toFun := fun x => Matrix.of fun i j => if h : i < j ∧ i ≠ 0 then x ⟨(i,j), h⟩ else if h' : j < i ∧ j ≠ 0 then -x ⟨(j,i), h'⟩ else 0
      map_add' := fun x y => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    ?_ ?_ ?_
  · intro x
    refine ⟨?_, ?_⟩
    · show Matrix.transpose _ = -_
      ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      rcases lt_trichotomy i j with h | h | h
      · simp only [h, not_lt_of_gt h, true_and, false_and, dif_neg, not_false_eq_true]
        split_ifs <;> simp
      · subst h; simp
      · simp only [h, not_lt_of_gt h, true_and, false_and, dif_neg, not_false_eq_true]
        split_ifs <;> simp
    · intro i hi
      simp [hi]
  · intro A ⟨hA, h0⟩
    have hA' : A.transpose = -A := hA
    have s : ∀ i j, A j i = -A i j := fun i j => by
      have := congrFun (congrFun hA' i) j; simpa using this
    have z : ∀ i, A i 0 = 0 := fun i => by
      by_cases hi : i = 0
      · subst hi; have := s 0 0; linarith
      · exact h0 i hi
    have z' : ∀ j, A 0 j = 0 := fun j => by rw [s j 0, z, neg_zero]
    ext i j
    simp only [LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    split_ifs with h h'
    · rfl
    · exact (s j i).symm
    · rcases lt_trichotomy i j with l | l | l
      · have : i = 0 := by
          by_contra c; exact h ⟨l, c⟩
        rw [this, z']
      · subst l; have := s i i; linarith
      · have : j = 0 := by
          by_contra c; exact h' ⟨l, c⟩
        rw [this, z]
  · intro x ⟨⟨i, j⟩, h⟩
    simp only [LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rw [dif_pos (show i < j ∧ i ≠ 0 from h)]

/- traceless matrices with a set of zero entries -/
lemma tl_dim (S : Submodule ℝ (Matrix (Fin 16) (Fin 16) ℝ)) (P : Fin 16 × Fin 16 → Prop) [DecidablePred P]
    (hP : ∀ i, P (i,i))
    (hS : ∀ A, A ∈ S ↔ Matrix.trace A = 0 ∧ ∀ i j, ¬ P (i,j) → A i j = 0) :
    Module.finrank ℝ S = Fintype.card {p : Fin 16 × Fin 16 // P p ∧ p ≠ (0,0)} := by
  let g : ({p : Fin 16 × Fin 16 // P p ∧ p ≠ (0,0)} → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ :=
    { toFun := fun x => Matrix.of fun i j =>
        if h : P (i,j) ∧ (i,j) ≠ (0,0) then x ⟨(i,j), h⟩
        else if (i,j) = (0,0) then -∑ k : Fin 15, x ⟨(k.succ,k.succ), hP _, by simp [Fin.succ_ne_zero]⟩ else 0
      map_add' := fun x y => by
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply, Finset.sum_add_distrib]
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext i j
        simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
        split_ifs <;> ring }
  have gd : ∀ x (k : Fin 15), g x k.succ k.succ = x ⟨(k.succ,k.succ), hP _, by simp [Fin.succ_ne_zero]⟩ := by
    intro x k
    show dite _ _ _ = _
    rw [dif_pos]
  have g0 : ∀ x, g x 0 0 = -∑ k : Fin 15, x ⟨(k.succ,k.succ), hP _, by simp [Fin.succ_ne_zero]⟩ := by
    intro x
    show dite _ _ _ = _
    rw [dif_neg (by simp), if_pos rfl]
  refine fr S LinearMap.id Subtype.val g ?_ ?_ ?_
  · intro x
    rw [hS]
    refine ⟨?_, ?_⟩
    · unfold Matrix.trace Matrix.diag
      rw [Fin.sum_univ_succ, g0]
      simp only [gd]
      ring
    · intro i j h
      show dite _ _ _ = _
      rw [dif_neg (fun c => h c.1), if_neg]
      intro c
      rw [c] at h
      exact h (hP 0)
  · intro A hA
    obtain ⟨ht, hz⟩ := (hS A).1 hA
    ext i j
    show dite _ _ _ = A i j
    split_ifs with h h'
    · rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      unfold Matrix.trace Matrix.diag at ht
      rw [Fin.sum_univ_succ] at ht
      show -∑ k : Fin 15, A k.succ k.succ = A 0 0
      linarith
    · symm
      apply hz
      intro c
      exact h ⟨c, h'⟩
  · intro x ⟨⟨i, j⟩, h⟩
    show dite _ _ _ = _
    rw [dif_pos h]

set_option maxRecDepth 100000 in
lemma sl_dim : Module.finrank ℝ (slR 16) = 255 := by
  rw [tl_dim (slR 16) (fun _ => True) (fun _ => trivial)]
  · rw [Fintype.card_subtype]; decide
  · intro A
    simp [slR]

set_option maxRecDepth 100000 in
lemma slStab_dim : Module.finrank ℝ (rayStab (slR 16)) = 240 := by
  rw [tl_dim (rayStab (slR 16)) (fun p => p.2 = 0 → p.1 = 0) (fun _ h => h)]
  · rw [Fintype.card_subtype]; decide
  · intro A
    show (Matrix.trace A = 0 ∧ _) ↔ _
    refine and_congr_right fun _ => ⟨fun h i j c => ?_, fun h i hi => h i 0 (fun c => hi (c rfl))⟩
    obtain ⟨hj, hi⟩ := Classical.not_imp.1 c
    subst hj; exact h i hi

/- sp dims: sp = J * symmetric -/
lemma sp_iff (A : Matrix (Fin 16) (Fin 16) ℝ) : A ∈ sp16R ↔ (sympJ16 * A).transpose = sympJ16 * A := by
  show A.transpose * sympJ16 + sympJ16 * A = 0 ↔ _
  rw [Matrix.transpose_mul, JT, Matrix.mul_neg]
  constructor
  · intro h
    exact neg_eq_of_add_eq_zero_right h
  · intro h
    rw [← h, add_neg_cancel]

lemma sp_dim_gen (T : Submodule ℝ (Matrix (Fin 16) (Fin 16) ℝ)) (P : Fin 16 → Fin 16 → Prop) [∀ a b, Decidable (P a b)]
    (Psym : ∀ a b, P a b → P b a)
    (hT : ∀ A, A ∈ T ↔ (sympJ16 * A).transpose = sympJ16 * A ∧ ∀ i j, ¬ P i j → (sympJ16 * A) i j = 0) :
    Module.finrank ℝ T = Fintype.card {p : Fin 16 × Fin 16 // p.1 ≤ p.2 ∧ P p.1 p.2} := by
  let s : ({p : Fin 16 × Fin 16 // p.1 ≤ p.2 ∧ P p.1 p.2} → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ :=
    { toFun := fun x => Matrix.of fun i j =>
        if h : i ≤ j ∧ P i j then x ⟨(i,j), h⟩ else if h' : j ≤ i ∧ P j i then x ⟨(j,i), h'⟩ else 0
      map_add' := fun x y => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ssym : ∀ x, (s x).transpose = s x := by
    intro x
    ext i j
    show dite (j ≤ i ∧ P j i) _ _ = dite (i ≤ j ∧ P i j) _ _
    by_cases h1 : i ≤ j ∧ P i j <;> by_cases h2 : j ≤ i ∧ P j i
    · have : i = j := le_antisymm h1.1 h2.1
      subst this; rfl
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have JJs : ∀ X : Matrix (Fin 16) (Fin 16) ℝ, sympJ16 * (-(sympJ16 * X)) = X := by
    intro X
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, JJ]; simp
  refine fr T (LinearMap.mulLeft ℝ sympJ16) Subtype.val
    { toFun := fun x => -(sympJ16 * s x)
      map_add' := fun x y => by rw [map_add, Matrix.mul_add, neg_add]
      map_smul' := fun c x => by rw [map_smul, Matrix.mul_smul, RingHom.id_apply, smul_neg] }
    ?_ ?_ ?_
  · intro x
    rw [hT]
    simp only [LinearMap.mulLeft_apply, LinearMap.coe_mk, AddHom.coe_mk, JJs]
    refine ⟨ssym x, fun i j h => ?_⟩
    show dite _ _ _ = _
    rw [dif_neg (fun c => h c.2), dif_neg (fun c => h (Psym _ _ c.2))]
  · intro A hA
    obtain ⟨hs, hz⟩ := (hT A).1 hA
    have sx : s (fun p => (sympJ16 * A) p.1.1 p.1.2) = sympJ16 * A := by
      ext i j
      show dite _ _ _ = _
      split_ifs with h h'
      · rfl
      · exact congrFun (congrFun hs i) j
      · symm
        apply hz
        intro c
        rcases le_total i j with l | l
        · exact h ⟨l, c⟩
        · exact h' ⟨l, Psym _ _ c⟩
    show -(sympJ16 * s (fun p => (sympJ16 * A) p.1.1 p.1.2)) = A
    rw [sx, ← Matrix.mul_assoc, JJ]; simp
  · intro x ⟨⟨i, j⟩, h⟩
    simp only [LinearMap.mulLeft_apply, LinearMap.coe_mk, AddHom.coe_mk, JJs]
    show dite _ _ _ = _
    rw [dif_pos h]

set_option maxRecDepth 100000 in
lemma sp_dim : Module.finrank ℝ sp16R = 136 := by
  rw [sp_dim_gen sp16R (fun _ _ => True) (fun _ _ _ => trivial)]
  · rw [Fintype.card_subtype]; decide
  · intro A
    rw [sp_iff]; simp

set_option maxRecDepth 100000 in
lemma spStab_dim : Module.finrank ℝ (rayStab sp16R) = 121 := by
  rw [sp_dim_gen (rayStab sp16R) (fun a b => ¬ (a = 0 ∧ b ≠ 8) ∧ ¬ (b = 0 ∧ a ≠ 8))
    (fun a b h => ⟨h.2, h.1⟩)]
  · rw [Fintype.card_subtype]; decide
  · intro A
    have JA : ∀ i : Fin 16, (sympJ16 * A) i 0 = ε i * A (σ i) 0 := by
      intro i
      rw [Matrix.mul_apply]
      simp [J_eq]
    have s0 : ∀ i : Fin 16, i ≠ 8 → σ i ≠ 0 := by unfold σ; decide
    have s1 : ∀ i : Fin 16, i ≠ 0 → σ (σ i) = i ∧ σ i ≠ 8 := by unfold σ; decide
    have eps : ∀ i, ε i ≠ 0 := by
      intro i; unfold ε; split_ifs <;> norm_num
    show (A ∈ sp16R ∧ _) ↔ _
    rw [sp_iff]
    refine and_congr_right fun hs => ⟨fun h i j c => ?_, fun h i hi => ?_⟩
    · have col : ∀ i, i ≠ 8 → (sympJ16 * A) i 0 = 0 := fun i hi => by
        rw [JA, h _ (s0 i hi), mul_zero]
      rcases not_and_or.1 c with c | c
      · obtain ⟨rfl, hj⟩ := not_not.1 c
        rw [show (sympJ16 * A) 0 j = (sympJ16 * A) j 0 from congrFun (congrFun hs j) 0]
        exact col j hj
      · obtain ⟨rfl, hi⟩ := not_not.1 c
        exact col i hi
    · have h1 := s1 i hi
      have := h (σ i) 0 (fun c => c.2 ⟨rfl, h1.2⟩)
      rw [JA, h1.1] at this
      exact (mul_eq_zero.1 this).resolve_left (eps _)

lemma c_dim : Module.finrank ℝ contactH14 = 14 := by
  have : contactH14 = LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 15 => ℝ) 7) := rfl
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 15 => ℝ) 7)
  rw [← this, LinearMap.range_eq_top.2 (fun x => ⟨fun _ => x, rfl⟩), finrank_top,
    Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

lemma heis : (∀ x y, heisBracket x y = -heisBracket y x) ∧
      (∀ x y z, heisBracket x (heisBracket y z) = 0) ∧
      (∃ x y, heisBracket x y ≠ 0) ∧
      (∀ x : (Fin 8 → ℝ) × (Fin 7 → ℝ), (∀ y, heisBracket x y = 0) ↔ x.1 = 0) := by
  have z : ∀ x y : (Fin 8 → ℝ) × (Fin 7 → ℝ), x.1 = 0 ∨ y.1 = 0 → heisBracket x y = 0 := by
    intro x y h
    refine Prod.ext rfl (funext fun k => ?_)
    show 2 * octMul x.1 (octConj y.1) k.succ = 0
    have c0 : octConj 0 = 0 := by funext i; simp [octConj]
    rcases h with h | h <;> rw [h] <;> try rw [c0]
    all_goals
      unfold octMul
      fin_cases k <;> simp [quatMul, quatConj]
  have key : ∀ x : (Fin 8 → ℝ) × (Fin 7 → ℝ), (∀ y, heisBracket x y = 0) → x.1 = 0 := by
    intro x h
    have H : ∀ (y : Fin 8 → ℝ) (k : Fin 7), octMul x.1 (octConj y) k.succ = 0 := by
      intro y k
      have := congrFun (congrArg Prod.snd (h (y, 0))) k
      simpa [heisBracket] using this
    have a := H (Pi.single 0 1)
    have b := H (Pi.single 1 1)
    have a0 := a 0
    have a1 := a 1
    have a2 := a 2
    have a3 := a 3
    have a4 := a 4
    have a5 := a 5
    have a6 := a 6
    have b0 := b 0
    simp [octMul, octConj, quatMul, quatConj, Fin.succ, Pi.single_apply, Fin.ext_iff] at a0 a1 a2 a3 a4 a5 a6 b0
    funext i
    fin_cases i <;> simp <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    refine Prod.ext (by simp [heisBracket]) (funext fun k => ?_)
    show 2 * octMul x.1 (octConj y.1) k.succ = -(2 * octMul y.1 (octConj x.1) k.succ)
    unfold octMul octConj
    fin_cases k <;> simp [quatMul, quatConj, Fin.succ, Fin.ext_iff] <;> ring
  · intro x y w
    exact z _ _ (Or.inr rfl)
  · by_contra c
    push Not at c
    have := key (Pi.single 0 1, 0) (fun y => c _ y)
    have := congrFun this 0
    simp at this
  · intro x
    exact ⟨key x, fun h y => z _ _ (Or.inl h)⟩

end OMA_H_S

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_74660.main := by
  open OMA_H_S OMA.S_mo_74660 in
  have h7 : Module.finrank ℝ (soR 7) = 21 := by
    rw [so_dim, Fintype.card_subtype]; decide
  refine ⟨⟨?_, ?_, h7, OMA_H_S.sl_dim, OMA_H_S.slStab_dim, OMA_H_S.sp_dim, OMA_H_S.spStab_dim, by rw [h7]⟩,
    ⟨?_, OMA_H_S.heis.1, OMA_H_S.heis.2.1, ?_, OMA_H_S.heis.2.2.1, OMA_H_S.heis.2.2.2⟩,
    OMA_H_S.so_irr, OMA_H_S.sl_irr, OMA_H_S.sp_inv, OMA_H_S.c_dim, OMA_H_S.sp_irr⟩
  · rw [OMA_H_S.so_dim, Fintype.card_subtype]; decide
  · rw [OMA_H_S.soStab_dim, Fintype.card_subtype]; decide
  · simp
  · intro x y w
    simp [OMA_H_S.heis.2.1]
