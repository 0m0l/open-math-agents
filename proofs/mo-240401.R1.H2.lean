import OMAReductions.R_mo_240401_R1

/-!
# Proof of `mo-240401.R1.H2`: a simplicial `n`-sphere has at least `n + 2` vertices

If a pure `n`-dimensional simplicial complex `X` on `m` vertices had `m < n + 2`,
then its facet of size `n + 1` forces `m = n + 1` and `X t` for every `t : Finset (Fin (n + 1))`.
Hence `realization X` is the entire standard `n`-simplex `Δ^n`.
On the other hand, `Sphere n` admits the fixed-point-free continuous antipodal involution `x ↦ -x`.
Conjugating by a homeomorphism `Δ^n ≃ₜ Sphere n` yields a fixed-point-free continuous self-map
of `Δ^n`, contradicting Brouwer's fixed point theorem on `Δ^n`.

We prove Brouwer's fixed point theorem on `Δ^n` from scratch via Sperner's lemma on the
Kuhn triangulation of the `(M + 1)`-subdivided standard `n`-simplex (proved by induction on `n`
using the explicit face-pivoting involution in monotone prefix-sum coordinates) and compactness
of `Δ^n`.
-/

namespace OMA.P_mo_240401_R1_H2

open Finset Filter Topology OMA.S_mo_240401
open scoped BigOperators

section ParityHelpers

/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
private lemma even_card_of_involution {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α) (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) : Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [card_empty] at hn
      exact ⟨0, by omega⟩
    · let y := f x
      have hy : y ∈ s := hmem x hx
      have hxy : y ≠ x := hne x hx
      let s' := (s.erase x).erase y
      have hy_er : y ∈ s.erase x := mem_erase.mpr ⟨hxy, hy⟩
      have hcard' : s'.card + 2 = k := by
        have h1 : s'.card + 1 = (s.erase x).card := card_erase_add_one hy_er
        have h2 : (s.erase x).card + 1 = s.card := card_erase_add_one hx
        omega
      have heven' : Even s'.card := by
        refine ih s'.card (by omega) s' ?_ ?_ ?_ rfl
        · intro z hz
          have hz1 : z ≠ y := (mem_erase.mp hz).1
          have hz2 : z ≠ x := (mem_erase.mp (mem_erase.mp hz).2).1
          have hzs : z ∈ s := (mem_erase.mp (mem_erase.mp hz).2).2
          refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hmem z hzs⟩⟩
          · intro hfy
            have := congrArg f hfy
            rw [hinv z hzs, show f y = x from hinv x hx] at this
            exact hz2 this
          · intro hfx
            have := congrArg f hfx
            rw [hinv z hzs] at this
            exact hz1 this
        · intro z hz
          exact hinv z (mem_of_mem_erase (mem_of_mem_erase hz))
        · intro z hz
          exact hne z (mem_of_mem_erase (mem_of_mem_erase hz))
      rw [← hcard']
      exact heven'.add (by exact ⟨1, by omega⟩)

/-- For any coloring `g : Fin (m + 2) → Fin (m + 2)` of the vertices of an `(m + 1)`-simplex,
the number of faces missing vertex `k` whose remaining vertices see all colors `0, ..., m`
has the same parity as the indicator that `g` is rainbow (surjective). -/
private lemma card_goodFace_mod_two {m : ℕ} (g : Fin (m + 2) → Fin (m + 2)) :
    (Finset.univ.filter fun k : Fin (m + 2) =>
      ∀ c : Fin (m + 1), ∃ j : Fin (m + 2), j ≠ k ∧ g j = c.castSucc).card % 2 =
      if (∀ c : Fin (m + 2), ∃ j : Fin (m + 2), g j = c) then 1 else 0 := by
  classical
  let good (k : Fin (m + 2)) : Prop :=
    ∀ c : Fin (m + 1), ∃ j : Fin (m + 2), j ≠ k ∧ g j = c.castSucc
  change (Finset.univ.filter good).card % 2 = _
  by_cases hrain : ∀ c : Fin (m + 2), ∃ j : Fin (m + 2), g j = c
  · rw [if_pos hrain]
    have hinj : Function.Injective g := Finite.injective_iff_surjective.mpr hrain
    obtain ⟨k₀, hk₀⟩ := hrain (Fin.last (m + 1))
    have hfilt : Finset.univ.filter good = {k₀} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hgk
        by_contra hk_ne
        have hgk_ne : g k ≠ Fin.last (m + 1) := by
          intro h
          exact hk_ne (hinj (h.trans hk₀.symm))
        let c : Fin (m + 1) := ⟨(g k).val, by
          have := (g k).isLt
          have : (g k).val ≠ m + 1 := fun hv => hgk_ne (Fin.ext hv)
          omega⟩
        obtain ⟨j, hjk, hgj⟩ := hgk c
        have hgj' : g j = g k := by
          apply Fin.ext
          simpa [c] using congrArg Fin.val hgj
        exact hjk (hinj hgj')
      · rintro rfl c
        obtain ⟨j, hj⟩ := hrain c.castSucc
        refine ⟨j, ?_, hj⟩
        intro hjk
        subst hjk
        rw [hk₀] at hj
        have := congrArg Fin.val hj
        simp at this
        omega
    rw [hfilt, card_singleton]
  · rw [if_neg hrain]
    by_cases hall : ∀ c : Fin (m + 1), ∃ j : Fin (m + 2), g j = c.castSucc
    · have hnoLast : ∀ j : Fin (m + 2), g j ≠ Fin.last (m + 1) := by
        intro j hj
        apply hrain
        intro c
        by_cases hc : c = Fin.last (m + 1)
        · exact ⟨j, hj.trans hc.symm⟩
        · have hlt : c.val < m + 1 := by
            have := c.isLt
            have : c.val ≠ m + 1 := fun hv => hc (Fin.ext hv)
            omega
          obtain ⟨j', hj'⟩ := hall ⟨c.val, hlt⟩
          exact ⟨j', hj'.trans (Fin.ext rfl)⟩
      let proj (j : Fin (m + 2)) : Fin (m + 1) :=
        ⟨(g j).val, by
          have := (g j).isLt
          have : (g j).val ≠ m + 1 := fun hv => hnoLast j (Fin.ext hv)
          omega⟩
      have hproj_eq (j : Fin (m + 2)) : (proj j).castSucc = g j := Fin.ext rfl
      let F (c : Fin (m + 1)) : Finset (Fin (m + 2)) :=
        Finset.univ.filter fun j => proj j = c
      have hF_pos (c : Fin (m + 1)) : 1 ≤ (F c).card := by
        obtain ⟨j, hj⟩ := hall c
        exact Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _,
          Fin.ext (by simpa [proj] using congrArg Fin.val hj)⟩⟩
      have hF_sum : ∑ c : Fin (m + 1), (F c).card = m + 2 := by
        have hpart := Finset.card_eq_sum_card_fiberwise
          (f := proj) (s := (Finset.univ : Finset (Fin (m + 2))))
          (t := (Finset.univ : Finset (Fin (m + 1)))) (fun _ _ => mem_univ _)
        simpa [F] using hpart.symm
      have hdiff_sum : ∑ c : Fin (m + 1), ((F c).card - 1) = 1 := by
        have h1 : ∑ c : Fin (m + 1), ((F c).card - 1 + 1) = m + 2 :=
          (Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hF_pos c)).trans hF_sum
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one] at h1
        omega
      have hex_c0 : ∃ c₀ : Fin (m + 1), 1 ≤ (F c₀).card - 1 := by
        by_contra h
        push Not at h
        have hz : ∑ c : Fin (m + 1), ((F c).card - 1) = 0 :=
          Finset.sum_eq_zero fun c _ => by have := h c; omega
        omega
      obtain ⟨c₀, hc₀⟩ := hex_c0
      have hc₀_le : (F c₀).card - 1 ≤ 1 := by
        have := Finset.single_le_sum (f := fun c : Fin (m + 1) => (F c).card - 1)
          (fun _ _ => Nat.zero_le _) (mem_univ c₀)
        omega
      have hc₀_card : (F c₀).card = 2 := by omega
      have hother_card (c : Fin (m + 1)) (hc : c ≠ c₀) : (F c).card = 1 := by
        have hsub : ((F c).card - 1) + ((F c₀).card - 1) ≤ 1 := by
          have hpair : ∑ x ∈ ({c, c₀} : Finset (Fin (m + 1))), ((F x).card - 1) ≤
              ∑ x : Fin (m + 1), ((F x).card - 1) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          rw [Finset.sum_pair hc, hdiff_sum] at hpair
          exact hpair
        have hp := hF_pos c
        omega
      have hfilt : Finset.univ.filter good = F c₀ := by
        ext k
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro hgk
          by_contra hk
          have hne : proj k ≠ c₀ := fun h => hk (mem_filter.mpr ⟨mem_univ _, h⟩)
          have h1 : (F (proj k)).card = 1 := hother_card (proj k) hne
          obtain ⟨j, hjk, hgj⟩ := hgk (proj k)
          have hj_mem : j ∈ F (proj k) :=
            mem_filter.mpr ⟨mem_univ _, Fin.ext (by simpa [proj] using congrArg Fin.val hgj)⟩
          have hk_mem : k ∈ F (proj k) := mem_filter.mpr ⟨mem_univ _, rfl⟩
          exact hjk (Finset.card_le_one.mp (le_of_eq h1) j hj_mem k hk_mem)
        · intro hk c
          have hk_eq : proj k = c₀ := (mem_filter.mp hk).2
          by_cases hc : c = c₀
          · have hgt : 1 < (F c).card := by rw [hc, hc₀_card]; omega
            obtain ⟨j, hj, hjk⟩ := Finset.exists_mem_ne hgt k
            exact ⟨j, hjk, (hproj_eq j).symm.trans (congrArg Fin.castSucc (mem_filter.mp hj).2)⟩
          · obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hF_pos c))
            refine ⟨j, ?_, (hproj_eq j).symm.trans (congrArg Fin.castSucc (mem_filter.mp hj).2)⟩
            intro hjk
            subst hjk
            exact hc ((mem_filter.mp hj).2.symm.trans hk_eq)
      rw [hfilt, hc₀_card]
    · push Not at hall
      obtain ⟨c, hc⟩ := hall
      have hfilt : Finset.univ.filter good = ∅ := by
        ext k
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro hgk
        obtain ⟨j, _, hj⟩ := hgk c
        exact hc j hj
      rw [hfilt, card_empty]

end ParityHelpers

section KuhnSperner

/-- Cyclic left shift on `Fin (m + 1)`: `i ↦ i + 1 (mod m + 1)`. -/
private def cycLeft (m : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun i := if h : i.val < m then ⟨i.val + 1, by omega⟩ else ⟨0, by omega⟩
  invFun i := if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else Fin.last m
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val < m
    · simp [h]
    · have hi : i.val = m := by omega
      simp [hi]
  right_inv i := by
    apply Fin.ext
    by_cases h : 0 < i.val
    · have hlt : i.val - 1 < m := by omega
      simp [h, hlt]
      omega
    · have hi : i.val = 0 := by omega
      simp [hi]

private lemma cycLeft_apply_lt {m : ℕ} (i : Fin (m + 1)) (h : i.val < m) :
    (cycLeft m i).val = i.val + 1 := by
  simp [cycLeft, h]

private lemma cycLeft_apply_last (m : ℕ) : cycLeft m (Fin.last m) = 0 := by
  apply Fin.ext
  simp [cycLeft]

private lemma cycLeft_symm_zero (m : ℕ) : (cycLeft m).symm 0 = Fin.last m := by
  apply Fin.ext
  simp [cycLeft]

private lemma cycLeft_symm_pos {m : ℕ} (i : Fin (m + 1)) (h : 0 < i.val) :
    ((cycLeft m).symm i).val = i.val - 1 := by
  change (if _ : 0 < i.val then (⟨i.val - 1, by omega⟩ : Fin (m + 1)) else Fin.last m).val = i.val - 1
  rw [dif_pos h]

/-- Extended monotone prefix-sum sequence with endpoints `0` and `M + 1`. -/
private def extVal (M : ℕ) {n : ℕ} (p : Fin n → ℕ) (i : ℕ) : ℕ :=
  if h0 : i = 0 then 0
  else if h1 : i ≤ n then p ⟨i - 1, by omega⟩
  else M + 1

/-- Barycentric integer coordinates corresponding to a monotone prefix-sum point `p`. -/
private def bary (M : ℕ) {n : ℕ} (p : Fin n → ℕ) (i : Fin (n + 1)) : ℕ :=
  extVal M p (i.val + 1) - extVal M p i.val

private lemma extVal_mono {M n : ℕ} {p : Fin n → ℕ}
    (hm : Monotone p) (hb : ∀ i, p i ≤ M + 1) {a b : ℕ} (hab : a ≤ b) :
    extVal M p a ≤ extVal M p b := by
  unfold extVal
  split_ifs with ha0 ha1 hb0 hb1 hb2
  · exact le_rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · omega
  · exact hm (show (⟨a - 1, by omega⟩ : Fin n) ≤ ⟨b - 1, by omega⟩ by
      change a - 1 ≤ b - 1; omega)
  · exact hb ⟨a - 1, by omega⟩
  · omega
  · omega
  · exact le_rfl

private lemma sum_bary {M n : ℕ} {p : Fin n → ℕ}
    (hm : Monotone p) (hb : ∀ i, p i ≤ M + 1) :
    ∑ i : Fin (n + 1), bary M p i = M + 1 := by
  have htel : ∀ k : ℕ, k ≤ n + 1 →
      ∑ i ∈ Finset.range k, (extVal M p (i + 1) - extVal M p i) = extVal M p k := by
    intro k hk
    induction k with
    | zero => simp [extVal]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hle : extVal M p k ≤ extVal M p (k + 1) := extVal_mono hm hb (by omega)
      omega
  have hsum : (∑ i : Fin (n + 1), bary M p i) =
      ∑ i ∈ Finset.range (n + 1), (extVal M p (i + 1) - extVal M p i) := by
    unfold bary
    exact Fin.sum_univ_eq_sum_range (fun i => extVal M p (i + 1) - extVal M p i) (n + 1)
  rw [hsum, htel (n + 1) le_rfl]
  simp [extVal]

/-- Kuhn simplex validity in prefix-sum coordinates on `Fin n → Fin (M + 1)`. -/
private def IsKuhn (n M : ℕ) (u : Fin n → Fin (M + 1)) (σ : Equiv.Perm (Fin n)) : Prop :=
  Monotone u ∧ ∀ i j : Fin n, i < j → u i = u j → σ.symm j < σ.symm i

private abbrev Kuhn (n M : ℕ) :=
  {S : (Fin n → Fin (M + 1)) × Equiv.Perm (Fin n) // IsKuhn n M S.1 S.2}

/-- The `k`-th vertex of the Kuhn simplex `(u, σ)` in prefix-sum coordinates. -/
private def kuhnVertex {n M : ℕ} (u : Fin n → Fin (M + 1)) (σ : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) (i : Fin n) : ℕ :=
  (u i).val + if (σ.symm i).val < k.val then 1 else 0

private lemma kuhnVertex_mono {n M : ℕ} {u : Fin n → Fin (M + 1)} {σ : Equiv.Perm (Fin n)}
    (hK : IsKuhn n M u σ) (k : Fin (n + 1)) : Monotone (kuhnVertex u σ k) := by
  intro i j hij
  unfold kuhnVertex
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hu : (u i).val ≤ (u j).val := hK.1 hij
    rcases eq_or_lt_of_le hu with heq | hult
    · have hσ : σ.symm j < σ.symm i := hK.2 i j hlt (Fin.ext heq)
      have hσ' : (σ.symm j).val < (σ.symm i).val := hσ
      split_ifs <;> omega
    · split_ifs <;> omega

private lemma kuhnVertex_le {n M : ℕ} (u : Fin n → Fin (M + 1)) (σ : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) (i : Fin n) : kuhnVertex u σ k i ≤ M + 1 := by
  unfold kuhnVertex
  have hi := (u i).isLt
  split_ifs <;> omega

/-- Embedding of an `m`-dimensional prefix-sum point into the `x_{m+1} = 0` facet of `Δ^{m+1}`. -/
private def liftLast (M : ℕ) {m : ℕ} (q : Fin m → ℕ) : Fin (m + 1) → ℕ :=
  Fin.snoc q (M + 1)

private lemma liftLast_mono {M m : ℕ} {q : Fin m → ℕ}
    (hm : Monotone q) (hb : ∀ i, q i ≤ M + 1) : Monotone (liftLast M q) := by
  intro i j
  unfold liftLast
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro _; simp
    · intro _; simp [Fin.snoc_castSucc, Fin.snoc_last, hb i']
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro hij
      exfalso
      have h1 : m ≤ j'.val := by simpa [Fin.le_def] using hij
      omega
    · intro hij
      simp only [Fin.snoc_castSucc]
      exact hm (Fin.castSucc_le_castSucc_iff.mp hij)

private lemma liftLast_le {M m : ℕ} {q : Fin m → ℕ}
    (hb : ∀ i, q i ≤ M + 1) (i : Fin (m + 1)) : liftLast M q i ≤ M + 1 := by
  unfold liftLast
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · simp
  · simpa [Fin.snoc_castSucc] using hb i'

private lemma bary_liftLast_last {M m : ℕ} (q : Fin m → ℕ) :
    bary M (liftLast M q) (Fin.last (m + 1)) = 0 := by
  unfold bary extVal liftLast
  have h1 : ¬ (m + 1 + 1 = 0) := by omega
  have h2 : ¬ (m + 1 + 1 ≤ m + 1) := by omega
  have h3 : ¬ (m + 1 = 0) := by omega
  have h4 : m + 1 ≤ m + 1 := le_rfl
  simp only [Fin.val_last, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
  have hidx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
  rw [hidx, Fin.snoc_last]
  omega

private lemma extVal_liftLast {M m : ℕ} (q : Fin m → ℕ) {i : ℕ} (hi : i ≤ m + 1) :
    extVal M (liftLast M q) i = extVal M q i := by
  unfold extVal liftLast
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases hle : i ≤ m
    · have hle1 : i ≤ m + 1 := by omega
      simp only [dif_neg h0, dif_pos hle1, dif_pos hle]
      have hidx : (⟨i - 1, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨i - 1, by omega⟩ := rfl
      rw [hidx, Fin.snoc_castSucc]
    · have heq : i = m + 1 := by omega
      subst heq
      simp only [dif_neg h0, dif_pos (le_refl (m + 1)), dif_neg hle]
      have hidx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
      rw [hidx, Fin.snoc_last]

private lemma bary_liftLast_castSucc {M m : ℕ} (q : Fin m → ℕ) (i : Fin (m + 1)) :
    bary M (liftLast M q) i.castSucc = bary M q i := by
  unfold bary
  simp only [Fin.val_castSucc]
  rw [extVal_liftLast q (by omega), extVal_liftLast q (by omega)]

/-- Interior-face predicate for a pair `(S, k)` in the Kuhn triangulation of `Δ^{m+1}`. -/
private def IsInterior {m M : ℕ} (S : Kuhn (m + 1) M) (k : Fin (m + 2)) : Prop :=
  if hk0 : k.val = 0 then
    (S.val.1 (S.val.2 0)).val < M
  else if hkl : k.val = m + 1 then
    0 < (S.val.1 (S.val.2 (Fin.last m))).val
  else
    let a := S.val.2 ⟨k.val - 1, by omega⟩
    let b := S.val.2 ⟨k.val, by omega⟩
    ¬ (b < a ∧ S.val.1 b = S.val.1 a)

/-- Explicit Kuhn pivot on `(S, k)` for `S : Kuhn (m + 1) M`, `k : Fin (m + 2)`. -/
private def pivotRaw {m M : ℕ} (S : Kuhn (m + 1) M) (k : Fin (m + 2))
    (hint : IsInterior S k) : Kuhn (m + 1) M × Fin (m + 2) :=
  if hk0 : k.val = 0 then
    let u := S.val.1
    let σ := S.val.2
    let a := σ 0
    have haM : (u a).val < M := by simpa [IsInterior, hk0, u, σ, a] using hint
    let u' : Fin (m + 1) → Fin (M + 1) :=
      fun i => if hia : i = a then ⟨(u i).val + 1, by rw [hia]; omega⟩ else u i
    let σ' : Equiv.Perm (Fin (m + 1)) := σ * cycLeft m
    have hK' : IsKuhn (m + 1) M u' σ' := by
      have ha_strict : ∀ j : Fin (m + 1), a < j → u a < u j := by
        intro j haj
        rcases eq_or_lt_of_le (S.property.1 haj.le) with heq | hlt
        · exfalso
          have hσ := S.property.2 a j haj heq
          have h0 : σ.symm a = 0 := σ.symm_apply_apply 0
          rw [h0] at hσ
          exact (Fin.not_lt_zero _) hσ
        · exact hlt
      refine ⟨?_, ?_⟩
      · intro i j hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · dsimp only [u']
          by_cases hia : i = a
          · subst hia
            have hjne : j ≠ a := hlt.ne'
            rw [dif_pos rfl, dif_neg hjne]
            have hlt' : (u a).val < (u j).val := ha_strict j hlt
            change (u a).val + 1 ≤ (u j).val
            omega
          · by_cases hja : j = a
            · subst hja
              rw [dif_neg hia, dif_pos rfl]
              have hle' : (u i).val ≤ (u a).val := S.property.1 hij
              change (u i).val ≤ (u a).val + 1
              omega
            · rw [dif_neg hia, dif_neg hja]
              exact S.property.1 hij
      · intro i j hij heq
        have hsymm (x : Fin (m + 1)) : σ'.symm x = (cycLeft m).symm (σ.symm x) := by
          simp [σ', Equiv.Perm.mul_def]
        rw [hsymm j, hsymm i]
        by_cases hia : i = a
        · subst hia
          have hjne : j ≠ a := hij.ne'
          have hσa : σ.symm a = 0 := σ.symm_apply_apply 0
          rw [hσa, cycLeft_symm_zero]
          have hσj_ne : σ.symm j ≠ 0 := by
            intro h0
            exact hjne (σ.symm.injective (h0.trans hσa.symm))
          have hσj_pos : 0 < (σ.symm j).val := Nat.pos_of_ne_zero (fun hv => hσj_ne (Fin.ext hv))
          rw [Fin.lt_def, cycLeft_symm_pos _ hσj_pos, Fin.val_last]
          have := (σ.symm j).isLt
          omega
        · by_cases hja : j = a
          · subst hja
            exfalso
            have hle' : (u i).val ≤ (u a).val := S.property.1 hij.le
            have heq' : (u i).val = (u a).val + 1 := by
              have := congrArg Fin.val heq
              simpa [u', hia] using this
            omega
          · have heq' : u i = u j := by simpa [u', hia, hja] using heq
            have hσ := S.property.2 i j hij heq'
            have hσa : σ.symm a = 0 := σ.symm_apply_apply 0
            have hσi_pos : 0 < (σ.symm i).val := by
              have hne : σ.symm i ≠ 0 := fun h0 => hia (σ.symm.injective (h0.trans hσa.symm))
              exact Nat.pos_of_ne_zero (fun hv => hne (Fin.ext hv))
            have hσj_pos : 0 < (σ.symm j).val := by
              have hne : σ.symm j ≠ 0 := fun h0 => hja (σ.symm.injective (h0.trans hσa.symm))
              exact Nat.pos_of_ne_zero (fun hv => hne (Fin.ext hv))
            rw [Fin.lt_def, cycLeft_symm_pos _ hσj_pos, cycLeft_symm_pos _ hσi_pos]
            have : (σ.symm j).val < (σ.symm i).val := hσ
            omega
    (⟨(u', σ'), hK'⟩, Fin.last (m + 1))
  else if hkl : k.val = m + 1 then
    let u := S.val.1
    let σ := S.val.2
    let a := σ (Fin.last m)
    have ha0 : 0 < (u a).val := by simpa [IsInterior, hk0, hkl, u, σ, a] using hint
    let u' : Fin (m + 1) → Fin (M + 1) :=
      fun i => if hia : i = a then ⟨(u i).val - 1, by omega⟩ else u i
    let σ' : Equiv.Perm (Fin (m + 1)) := σ * (cycLeft m).symm
    have hK' : IsKuhn (m + 1) M u' σ' := by
      have ha_strict : ∀ i : Fin (m + 1), i < a → u i < u a := by
        intro i hia
        rcases eq_or_lt_of_le (S.property.1 hia.le) with heq | hlt
        · exfalso
          have hσ := S.property.2 i a hia heq
          have hl : σ.symm a = Fin.last m := σ.symm_apply_apply (Fin.last m)
          rw [hl] at hσ
          have : m < (σ.symm i).val := hσ
          have := (σ.symm i).isLt
          omega
        · exact hlt
      refine ⟨?_, ?_⟩
      · intro i j hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · dsimp only [u']
          by_cases hia : i = a
          · subst hia
            have hjne : j ≠ a := hlt.ne'
            rw [dif_pos rfl, dif_neg hjne]
            have hle' : (u a).val ≤ (u j).val := S.property.1 hij
            change (u a).val - 1 ≤ (u j).val
            omega
          · by_cases hja : j = a
            · subst hja
              rw [dif_neg hia, dif_pos rfl]
              have hlt' : (u i).val < (u a).val := ha_strict i hlt
              change (u i).val ≤ (u a).val - 1
              omega
            · rw [dif_neg hia, dif_neg hja]
              exact S.property.1 hij
      · intro i j hij heq
        have hsymm (x : Fin (m + 1)) : σ'.symm x = cycLeft m (σ.symm x) := by
          simp [σ', Equiv.Perm.mul_def]
        rw [hsymm j, hsymm i]
        by_cases hja : j = a
        · subst hja
          have hine : i ≠ a := hij.ne
          have hl : σ.symm a = Fin.last m := σ.symm_apply_apply (Fin.last m)
          rw [hl, cycLeft_apply_last]
          have hσi_lt : (σ.symm i).val < m := by
            have hne : σ.symm i ≠ Fin.last m := fun h => hine (σ.symm.injective (h.trans hl.symm))
            have := (σ.symm i).isLt
            have : (σ.symm i).val ≠ m := fun hv => hne (Fin.ext hv)
            omega
          rw [Fin.lt_def, cycLeft_apply_lt _ hσi_lt]
          simp
        · by_cases hia : i = a
          · subst hia
            exfalso
            have hle' : (u a).val ≤ (u j).val := S.property.1 hij.le
            have heq' : (u a).val - 1 = (u j).val := by
              have := congrArg Fin.val heq
              simpa [u', hja] using this
            omega
          · have heq' : u i = u j := by simpa [u', hia, hja] using heq
            have hσ := S.property.2 i j hij heq'
            have hl : σ.symm a = Fin.last m := σ.symm_apply_apply (Fin.last m)
            have hσi_lt : (σ.symm i).val < m := by
              have hne : σ.symm i ≠ Fin.last m := fun h => hia (σ.symm.injective (h.trans hl.symm))
              have := (σ.symm i).isLt
              have : (σ.symm i).val ≠ m := fun hv => hne (Fin.ext hv)
              omega
            have hσj_lt : (σ.symm j).val < m := by
              have hne : σ.symm j ≠ Fin.last m := fun h => hja (σ.symm.injective (h.trans hl.symm))
              have := (σ.symm j).isLt
              have : (σ.symm j).val ≠ m := fun hv => hne (Fin.ext hv)
              omega
            rw [Fin.lt_def, cycLeft_apply_lt _ hσj_lt, cycLeft_apply_lt _ hσi_lt]
            have : (σ.symm j).val < (σ.symm i).val := hσ
            omega
    (⟨(u', σ'), hK'⟩, 0)
  else
    let u := S.val.1
    let σ := S.val.2
    let p₁ : Fin (m + 1) := ⟨k.val - 1, by omega⟩
    let p₂ : Fin (m + 1) := ⟨k.val, by omega⟩
    let sw : Equiv.Perm (Fin (m + 1)) := Equiv.swap p₁ p₂
    let σ' : Equiv.Perm (Fin (m + 1)) := σ * sw
    have hnot : ¬ (σ p₂ < σ p₁ ∧ u (σ p₂) = u (σ p₁)) := by
      simpa [IsInterior, hk0, hkl, u, σ, p₁, p₂] using hint
    have hK' : IsKuhn (m + 1) M u σ' := by
      refine ⟨S.property.1, ?_⟩
      intro i j hij heq
      have hσ := S.property.2 i j hij heq
      have hσv : (σ.symm j).val < (σ.symm i).val := hσ
      have hsymm (x : Fin (m + 1)) : σ'.symm x = sw (σ.symm x) := by
        simp [σ', sw, Equiv.Perm.mul_def]
      rw [hsymm j, hsymm i]
      by_cases hj1 : σ.symm j = p₁
      · by_cases hi2 : σ.symm i = p₂
        · exfalso
          have hjeq : j = σ p₁ := by rw [← hj1, σ.apply_symm_apply]
          have hieq : i = σ p₂ := by rw [← hi2, σ.apply_symm_apply]
          exact hnot ⟨by rwa [← hieq, ← hjeq], by rwa [← hieq, ← hjeq]⟩
        · have hi1 : σ.symm i ≠ p₁ := fun h => ne_of_lt hσ (hj1.trans h.symm)
          have hval : k.val < (σ.symm i).val := by
            rw [hj1] at hσv
            have h2 : (σ.symm i).val ≠ k.val := fun hv => hi2 (Fin.ext hv)
            simp only [p₁] at hσv
            omega
          rw [hj1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          exact Fin.lt_def.mpr hval
      · by_cases hj2 : σ.symm j = p₂
        · have hi1 : σ.symm i ≠ p₁ := by
            intro h
            rw [hj2, h] at hσv
            simp only [p₁, p₂] at hσv
            omega
          have hi2 : σ.symm i ≠ p₂ := fun h => ne_of_lt hσ (hj2.trans h.symm)
          rw [hj2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          rw [hj2] at hσv
          simp only [p₂] at hσv
          exact Fin.lt_def.mpr (by simp only [p₁]; omega)
        · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
          by_cases hi1 : σ.symm i = p₁
          · rw [hi1, Equiv.swap_apply_left]
            rw [hi1] at hσv
            simp only [p₁] at hσv
            exact Fin.lt_def.mpr (by simp only [p₂]; omega)
          · by_cases hi2 : σ.symm i = p₂
            · rw [hi2, Equiv.swap_apply_right]
              rw [hi2] at hσv
              simp only [p₂] at hσv
              have h2 : (σ.symm j).val ≠ k.val - 1 := fun hv => hj1 (Fin.ext hv)
              exact Fin.lt_def.mpr (by simp only [p₁]; omega)
            · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
              exact hσ
    (⟨(u, σ'), hK'⟩, k)

private lemma pivotRaw_eq_zero {m M : ℕ} (S : Kuhn (m + 1) M) (k : Fin (m + 2))
    (hint : IsInterior S k) (hk0 : k.val = 0) :
    (pivotRaw S k hint).1.val.1 =
      (fun i => if hia : i = S.val.2 0 then
        ⟨(S.val.1 i).val + 1, by
          have haM : (S.val.1 (S.val.2 0)).val < M := by simpa [IsInterior, hk0] using hint
          rw [hia]; omega⟩
        else S.val.1 i) ∧
    (pivotRaw S k hint).1.val.2 = S.val.2 * cycLeft m ∧
    (pivotRaw S k hint).2 = Fin.last (m + 1) := by
  unfold pivotRaw
  rw [dif_pos hk0]
  exact ⟨rfl, rfl, rfl⟩

private lemma pivotRaw_eq_last {m M : ℕ} (S : Kuhn (m + 1) M) (k : Fin (m + 2))
    (hint : IsInterior S k) (hk0 : k.val ≠ 0) (hkl : k.val = m + 1) :
    (pivotRaw S k hint).1.val.1 =
      (fun i => if _ : i = S.val.2 (Fin.last m) then
        ⟨(S.val.1 i).val - 1, by omega⟩
        else S.val.1 i) ∧
    (pivotRaw S k hint).1.val.2 = S.val.2 * (cycLeft m).symm ∧
    (pivotRaw S k hint).2 = 0 := by
  unfold pivotRaw
  rw [dif_neg hk0, dif_pos hkl]
  exact ⟨rfl, rfl, rfl⟩

private lemma pivotRaw_eq_mid {m M : ℕ} (S : Kuhn (m + 1) M) (k : Fin (m + 2))
    (hint : IsInterior S k) (hk0 : k.val ≠ 0) (hkl : k.val ≠ m + 1) :
    (pivotRaw S k hint).1.val.1 = S.val.1 ∧
    (pivotRaw S k hint).1.val.2 =
      S.val.2 * Equiv.swap (⟨k.val - 1, by omega⟩ : Fin (m + 1)) ⟨k.val, by omega⟩ ∧
    (pivotRaw S k hint).2 = k := by
  unfold pivotRaw
  rw [dif_neg hk0, dif_neg hkl]
  exact ⟨rfl, rfl, rfl⟩

private lemma pivotRaw_isInterior {m M : ℕ} (S : Kuhn (m + 1) M) (k : Fin (m + 2))
    (hint : IsInterior S k) :
    IsInterior (pivotRaw S k hint).1 (pivotRaw S k hint).2 := by
  by_cases hk0 : k.val = 0
  · obtain ⟨hu, hσ, hk⟩ := pivotRaw_eq_zero S k hint hk0
    unfold IsInterior
    rw [hk, hσ, hu]
    have hk0' : ¬ ((Fin.last (m + 1) : Fin (m + 2)).val = 0) := by simp
    have hkl' : (Fin.last (m + 1) : Fin (m + 2)).val = m + 1 := by simp
    rw [dif_neg hk0', dif_pos hkl']
    have hmul : (S.val.2 * cycLeft m) (Fin.last m) = S.val.2 0 := by
      simp [Equiv.Perm.mul_apply, cycLeft_apply_last]
    rw [hmul]
    dsimp only
    rw [dif_pos rfl]
    simp
  · by_cases hkl : k.val = m + 1
    · obtain ⟨hu, hσ, hk⟩ := pivotRaw_eq_last S k hint hk0 hkl
      unfold IsInterior
      rw [hk, hσ, hu]
      have hk0' : ((0 : Fin (m + 2)).val = 0) := rfl
      rw [dif_pos hk0']
      have hmul : (S.val.2 * (cycLeft m).symm) 0 = S.val.2 (Fin.last m) := by
        simp [Equiv.Perm.mul_apply, cycLeft_symm_zero]
      rw [hmul]
      dsimp only
      rw [dif_pos rfl]
      have ha0 : 0 < (S.val.1 (S.val.2 (Fin.last m))).val := by
        simpa [IsInterior, hk0, hkl] using hint
      have haM : (S.val.1 (S.val.2 (Fin.last m))).val < M + 1 := (S.val.1 _).isLt
      change (S.val.1 (S.val.2 (Fin.last m))).val - 1 < M
      omega
    · obtain ⟨hu, hσ, hk⟩ := pivotRaw_eq_mid S k hint hk0 hkl
      unfold IsInterior
      rw [hk, hσ, hu, dif_neg hk0, dif_neg hkl]
      dsimp only
      let p₁ : Fin (m + 1) := ⟨k.val - 1, by omega⟩
      let p₂ : Fin (m + 1) := ⟨k.val, by omega⟩
      have h1 : (S.val.2 * Equiv.swap p₁ p₂) p₂ = S.val.2 p₁ := by
        simp [Equiv.Perm.mul_apply]
      have h2 : (S.val.2 * Equiv.swap p₁ p₂) p₁ = S.val.2 p₂ := by
        simp [Equiv.Perm.mul_apply]
      change ¬ ((S.val.2 * Equiv.swap p₁ p₂) p₂ < (S.val.2 * Equiv.swap p₁ p₂) p₁ ∧
        S.val.1 ((S.val.2 * Equiv.swap p₁ p₂) p₂) = S.val.1 ((S.val.2 * Equiv.swap p₁ p₂) p₁))
      rw [h1, h2]
      rintro ⟨hlt, heq⟩
      have hσ' := S.property.2 (S.val.2 p₁) (S.val.2 p₂) hlt heq
      rw [S.val.2.symm_apply_apply, S.val.2.symm_apply_apply] at hσ'
      have : k.val < k.val - 1 := hσ'
      omega

private lemma pivotRaw_invol {m M : ℕ} (S : Kuhn (m + 1) M) (k : Fin (m + 2))
    (hint : IsInterior S k) :
    pivotRaw (pivotRaw S k hint).1 (pivotRaw S k hint).2 (pivotRaw_isInterior S k hint) =
      (S, k) := by
  let q := pivotRaw S k hint
  have hqI : IsInterior q.1 q.2 := pivotRaw_isInterior S k hint
  change pivotRaw q.1 q.2 hqI = (S, k)
  by_cases hk0 : k.val = 0
  · obtain ⟨hu1, hσ1, hk1⟩ := pivotRaw_eq_zero S k hint hk0
    have hq0 : q.2.val ≠ 0 := by simp [q, hk1]
    have hql : q.2.val = m + 1 := by simp [q, hk1]
    obtain ⟨hu2, hσ2, hk2⟩ := pivotRaw_eq_last q.1 q.2 hqI hq0 hql
    have hmul : q.1.val.2 (Fin.last m) = S.val.2 0 := by
      simp [q, hσ1, Equiv.Perm.mul_apply, cycLeft_apply_last]
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Fin.ext (by rw [hk2]; simp [hk0]))
    · funext i
      apply Fin.ext
      have hq1_val : (q.1.val.1 i).val =
          if i = S.val.2 0 then (S.val.1 i).val + 1 else (S.val.1 i).val := by
        have h := congrArg (fun f : Fin (m + 1) → Fin (M + 1) => (f i).val) hu1
        change (q.1.val.1 i).val = _ at h
        rw [h]
        by_cases hia : i = S.val.2 0 <;> simp [hia]
      have hq2_val : ((pivotRaw q.1 q.2 hqI).1.val.1 i).val =
          if i = q.1.val.2 (Fin.last m) then (q.1.val.1 i).val - 1 else (q.1.val.1 i).val := by
        have h := congrArg (fun f : Fin (m + 1) → Fin (M + 1) => (f i).val) hu2
        rw [h]
        by_cases hia : i = q.1.val.2 (Fin.last m) <;> simp [hia]
      rw [hq2_val, hmul, hq1_val]
      by_cases hia : i = S.val.2 0 <;> simp [hia]
    · rw [hσ2, show q.1.val.2 = S.val.2 * cycLeft m from hσ1]
      apply Equiv.ext
      intro x
      simp [Equiv.Perm.mul_apply]
  · by_cases hkl : k.val = m + 1
    · obtain ⟨hu1, hσ1, hk1⟩ := pivotRaw_eq_last S k hint hk0 hkl
      have hq0 : q.2.val = 0 := by simp [q, hk1]
      obtain ⟨hu2, hσ2, hk2⟩ := pivotRaw_eq_zero q.1 q.2 hqI hq0
      have hmul : q.1.val.2 0 = S.val.2 (Fin.last m) := by
        simp [q, hσ1, Equiv.Perm.mul_apply, cycLeft_symm_zero]
      have ha0 : 0 < (S.val.1 (S.val.2 (Fin.last m))).val := by
        simpa [IsInterior, hk0, hkl] using hint
      refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Fin.ext (by rw [hk2]; simp [hkl]))
      · funext i
        apply Fin.ext
        have hq1_val : (q.1.val.1 i).val =
            if i = S.val.2 (Fin.last m) then (S.val.1 i).val - 1 else (S.val.1 i).val := by
          have h := congrArg (fun f : Fin (m + 1) → Fin (M + 1) => (f i).val) hu1
          change (q.1.val.1 i).val = _ at h
          rw [h]
          by_cases hia : i = S.val.2 (Fin.last m) <;> simp [hia]
        have hq2_val : ((pivotRaw q.1 q.2 hqI).1.val.1 i).val =
            if i = q.1.val.2 0 then (q.1.val.1 i).val + 1 else (q.1.val.1 i).val := by
          have h := congrArg (fun f : Fin (m + 1) → Fin (M + 1) => (f i).val) hu2
          rw [h]
          by_cases hia : i = q.1.val.2 0 <;> simp [hia]
        rw [hq2_val, hmul, hq1_val]
        by_cases hia : i = S.val.2 (Fin.last m)
        · subst hia; simp; omega
        · simp [hia]
      · rw [hσ2, show q.1.val.2 = S.val.2 * (cycLeft m).symm from hσ1]
        apply Equiv.ext
        intro x
        simp [Equiv.Perm.mul_apply]
    · obtain ⟨hu1, hσ1, hk1⟩ := pivotRaw_eq_mid S k hint hk0 hkl
      have hq0 : q.2.val ≠ 0 := by simpa [q, hk1] using hk0
      have hql : q.2.val ≠ m + 1 := by simpa [q, hk1] using hkl
      obtain ⟨hu2, hσ2, hk2⟩ := pivotRaw_eq_mid q.1 q.2 hqI hq0 hql
      refine Prod.ext (Subtype.ext (Prod.ext (hu2.trans hu1) ?_)) (hk2.trans hk1)
      have hq2 : q.2 = k := hk1
      have hsw : Equiv.swap (⟨q.2.val - 1, by omega⟩ : Fin (m + 1)) ⟨q.2.val, by omega⟩ =
          Equiv.swap (⟨k.val - 1, by omega⟩ : Fin (m + 1)) ⟨k.val, by omega⟩ := by
        simp [hq2]
      rw [hσ2, show q.1.val.2 = S.val.2 * Equiv.swap (⟨k.val - 1, by omega⟩ : Fin (m + 1))
          ⟨k.val, by omega⟩ from hσ1, hsw, mul_assoc, Equiv.swap_mul_self, mul_one]

private lemma pivotRaw_ne {m M : ℕ} (S : Kuhn (m + 1) M) (k : Fin (m + 2))
    (hint : IsInterior S k) : pivotRaw S k hint ≠ (S, k) := by
  by_cases hk0 : k.val = 0
  · obtain ⟨_, _, hk1⟩ := pivotRaw_eq_zero S k hint hk0
    intro h
    have h2 : (pivotRaw S k hint).2.val = k.val := congrArg (fun p => p.2.val) h
    rw [hk1, hk0] at h2
    simp at h2
  · by_cases hkl : k.val = m + 1
    · obtain ⟨_, _, hk1⟩ := pivotRaw_eq_last S k hint hk0 hkl
      intro h
      have h2 : (pivotRaw S k hint).2.val = k.val := congrArg (fun p => p.2.val) h
      rw [hk1, hkl] at h2
      simp at h2
    · obtain ⟨_, hσ1, _⟩ := pivotRaw_eq_mid S k hint hk0 hkl
      intro h
      have hσ : (pivotRaw S k hint).1.val.2 = S.val.2 := congrArg (fun p => p.1.val.2) h
      rw [hσ1] at hσ
      let p₁ : Fin (m + 1) := ⟨k.val - 1, by omega⟩
      let p₂ : Fin (m + 1) := ⟨k.val, by omega⟩
      have hev := congrArg (fun τ : Equiv.Perm (Fin (m + 1)) => τ p₁) hσ
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hev
      have h12 : p₂ = p₁ := S.val.2.injective hev
      have : k.val = k.val - 1 := congrArg Fin.val h12
      omega

/-- The set of `m + 1` vertices of the `k`-th face of a Kuhn simplex `S`. -/
private def faceVerts {m M : ℕ} (S : Kuhn (m + 1) M) (k : Fin (m + 2)) :
    Finset (Fin (m + 1) → ℕ) :=
  (Finset.univ.erase k).image fun j => kuhnVertex S.val.1 S.val.2 j

private lemma pivotRaw_faceVerts {m M : ℕ} (S : Kuhn (m + 1) M) (k : Fin (m + 2))
    (hint : IsInterior S k) :
    faceVerts (pivotRaw S k hint).1 (pivotRaw S k hint).2 = faceVerts S k := by
  classical
  by_cases hk0 : k.val = 0
  · obtain ⟨hu1, hσ1, hk1⟩ := pivotRaw_eq_zero S k hint hk0
    have hk_eq : k = 0 := Fin.ext hk0
    let u := S.val.1
    let σ := S.val.2
    let a := σ 0
    have hvert (j : Fin (m + 1)) :
        kuhnVertex (pivotRaw S k hint).1.val.1 (pivotRaw S k hint).1.val.2 j.castSucc =
        kuhnVertex u σ j.succ := by
      rw [hu1, hσ1]
      funext i
      unfold kuhnVertex
      have hsymm : (σ * cycLeft m).symm i = (cycLeft m).symm (σ.symm i) := by
        simp [Equiv.Perm.mul_def]
      rw [hsymm]
      by_cases hia : i = a
      · subst hia
        have h0 : σ.symm a = 0 := σ.symm_apply_apply 0
        dsimp only
        rw [dif_pos rfl, h0, cycLeft_symm_zero]
        have h1 : ¬ (m < j.val) := by omega
        have h2 : 0 < j.val + 1 := by omega
        simp [h1, h2, u]
      · dsimp only
        rw [dif_neg hia]
        have h0 : σ.symm a = 0 := σ.symm_apply_apply 0
        have hpos : 0 < (σ.symm i).val := by
          have hne : σ.symm i ≠ 0 := fun h => hia (σ.symm.injective (h.trans h0.symm))
          exact Nat.pos_of_ne_zero (fun hv => hne (Fin.ext hv))
        rw [cycLeft_symm_pos _ hpos]
        have hiff : (σ.symm i).val - 1 < j.val ↔ (σ.symm i).val < j.val + 1 := by omega
        simp [hiff, u]
    ext v
    simp only [faceVerts, hk1, mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hlt : j.val < m + 1 := by
        have := j.isLt
        have : j.val ≠ m + 1 := fun hv => hj (Fin.ext hv)
        omega
      let j' : Fin (m + 1) := ⟨j.val, hlt⟩
      have hj_eq : j = j'.castSucc := Fin.ext rfl
      refine ⟨j'.succ, by rw [hk_eq]; exact Fin.succ_ne_zero j', ?_⟩
      rw [hj_eq]
      exact (hvert j').symm
    · rintro ⟨j, hj, rfl⟩
      have hj0 : j ≠ 0 := hk_eq ▸ hj
      have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun hv => hj0 (Fin.ext hv))
      let j' : Fin (m + 1) := ⟨j.val - 1, by omega⟩
      have hj_eq : j = j'.succ := Fin.ext (by simp [j']; omega)
      refine ⟨j'.castSucc, Fin.castSucc_ne_last j', ?_⟩
      rw [hj_eq]
      exact hvert j'
  · by_cases hkl : k.val = m + 1
    · obtain ⟨hu1, hσ1, hk1⟩ := pivotRaw_eq_last S k hint hk0 hkl
      have hk_eq : k = Fin.last (m + 1) := Fin.ext hkl
      let u := S.val.1
      let σ := S.val.2
      let a := σ (Fin.last m)
      have ha0 : 0 < (u a).val := by simpa [IsInterior, hk0, hkl, u, σ, a] using hint
      have hvert (j : Fin (m + 1)) :
          kuhnVertex (pivotRaw S k hint).1.val.1 (pivotRaw S k hint).1.val.2 j.succ =
          kuhnVertex u σ j.castSucc := by
        rw [hu1, hσ1]
        funext i
        unfold kuhnVertex
        have hsymm : (σ * (cycLeft m).symm).symm i = cycLeft m (σ.symm i) := by
          simp [Equiv.Perm.mul_def]
        rw [hsymm]
        by_cases hia : i = a
        · subst hia
          have hl : σ.symm a = Fin.last m := σ.symm_apply_apply (Fin.last m)
          have hval1 : (cycLeft m (σ.symm a)).val = 0 := by rw [hl, cycLeft_apply_last]; rfl
          have hval2 : (σ.symm a).val = m := by rw [hl]; rfl
          dsimp only
          rw [dif_pos rfl, hval1, hval2]
          have h1 : 0 < j.val + 1 := by omega
          have h2 : ¬ (m < j.val) := by omega
          simp only [Fin.val_succ, h1, ↓reduceIte, Fin.val_castSucc, h2, add_zero]
          change (u a).val - 1 + 1 = (u a).val
          omega
        · dsimp only
          rw [dif_neg hia]
          have hl : σ.symm a = Fin.last m := σ.symm_apply_apply (Fin.last m)
          have hlt : (σ.symm i).val < m := by
            have hne : σ.symm i ≠ Fin.last m := fun h => hia (σ.symm.injective (h.trans hl.symm))
            have := (σ.symm i).isLt
            have : (σ.symm i).val ≠ m := fun hv => hne (Fin.ext hv)
            omega
          rw [cycLeft_apply_lt _ hlt]
          have hiff : (σ.symm i).val + 1 < j.val + 1 ↔ (σ.symm i).val < j.val := by omega
          simp [hiff, u]
      ext v
      simp only [faceVerts, hk1, mem_image, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun hv => hj (Fin.ext hv))
        let j' : Fin (m + 1) := ⟨j.val - 1, by omega⟩
        have hj_eq : j = j'.succ := Fin.ext (by simp [j']; omega)
        refine ⟨j'.castSucc, by rw [hk_eq]; exact Fin.castSucc_ne_last j', ?_⟩
        rw [hj_eq]
        exact (hvert j').symm
      · rintro ⟨j, hj, rfl⟩
        have hjl : j ≠ Fin.last (m + 1) := hk_eq ▸ hj
        have hlt : j.val < m + 1 := by
          have := j.isLt
          have : j.val ≠ m + 1 := fun hv => hjl (Fin.ext hv)
          omega
        let j' : Fin (m + 1) := ⟨j.val, hlt⟩
        have hj_eq : j = j'.castSucc := Fin.ext rfl
        refine ⟨j'.succ, Fin.succ_ne_zero j', ?_⟩
        rw [hj_eq]
        exact hvert j'
    · obtain ⟨hu1, hσ1, hk1⟩ := pivotRaw_eq_mid S k hint hk0 hkl
      let p₁ : Fin (m + 1) := ⟨k.val - 1, by omega⟩
      let p₂ : Fin (m + 1) := ⟨k.val, by omega⟩
      let sw := Equiv.swap p₁ p₂
      have hvert (j : Fin (m + 2)) (hj : j ≠ k) :
          kuhnVertex (pivotRaw S k hint).1.val.1 (pivotRaw S k hint).1.val.2 j =
          kuhnVertex S.val.1 S.val.2 j := by
        rw [hu1, hσ1]
        funext i
        unfold kuhnVertex
        have hsymm : (S.val.2 * sw).symm i = sw (S.val.2.symm i) := by
          simp [sw, Equiv.Perm.mul_def]
        rw [hsymm]
        have hjne : j.val ≠ k.val := fun hv => hj (Fin.ext hv)
        have hiff : (sw (S.val.2.symm i)).val < j.val ↔ (S.val.2.symm i).val < j.val := by
          by_cases h1 : S.val.2.symm i = p₁
          · rw [h1, Equiv.swap_apply_left]
            simp only [p₁, p₂]
            omega
          · by_cases h2 : S.val.2.symm i = p₂
            · rw [h2, Equiv.swap_apply_right]
              simp only [p₁, p₂]
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp [hiff]
      ext v
      simp only [faceVerts, hk1, mem_image, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, (hvert j hj).symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, hvert j hj⟩

/-- A boundary face `(S, k)` with `k ≠ 0` lies on a facet `x_r = 0` with `r < m + 1`, so
a Sperner coloring cannot realize all colors `{0, ..., m}` on its vertices. -/
private lemma not_goodFace_of_boundary_ne_zero {m M : ℕ}
    (c : (Fin (m + 1) → ℕ) → Fin (m + 2))
    (hsperner : ∀ p : Fin (m + 1) → ℕ, Monotone p → (∀ i, p i ≤ M + 1) → 0 < bary M p (c p))
    (S : Kuhn (m + 1) M) (k : Fin (m + 2)) (hnb : ¬ IsInterior S k) (hk0 : k.val ≠ 0) :
    ¬ ∀ r : Fin (m + 1), ∃ j : Fin (m + 2), j ≠ k ∧
      c (kuhnVertex S.val.1 S.val.2 j) = r.castSucc := by
  intro hgood
  by_cases hkl : k.val = m + 1
  · have ha0 : (S.val.1 (S.val.2 (Fin.last m))).val = 0 := by
      have h1 : ¬ (0 < (S.val.1 (S.val.2 (Fin.last m))).val) := by
        simpa [IsInterior, hk0, hkl] using hnb
      omega
    have hzero : S.val.2 (Fin.last m) = 0 := by
      by_contra hne
      have hlt : (0 : Fin (m + 1)) < S.val.2 (Fin.last m) :=
        Fin.pos_of_ne_zero hne
      have hu0 : S.val.1 0 = S.val.1 (S.val.2 (Fin.last m)) := by
        apply Fin.ext
        have hle := S.property.1 hlt.le
        change (S.val.1 0).val = (S.val.1 (S.val.2 (Fin.last m))).val
        have : (S.val.1 0).val ≤ (S.val.1 (S.val.2 (Fin.last m))).val := hle
        omega
      have hσ := S.property.2 0 (S.val.2 (Fin.last m)) hlt hu0
      rw [S.val.2.symm_apply_apply] at hσ
      have : m < (S.val.2.symm 0).val := hσ
      have := (S.val.2.symm 0).isLt
      omega
    obtain ⟨j, hjk, hjc⟩ := hgood 0
    have hjm : j.val < m + 1 := by
      have := j.isLt
      have : j.val ≠ m + 1 := fun hv => hjk (Fin.ext (hv.trans hkl.symm))
      omega
    have hsp := hsperner (kuhnVertex S.val.1 S.val.2 j)
      (kuhnVertex_mono S.property j) (kuhnVertex_le S.val.1 S.val.2 j)
    rw [hjc] at hsp
    have hb0 : bary M (kuhnVertex S.val.1 S.val.2 j) (0 : Fin (m + 1)).castSucc = 0 := by
      have hsymm0 : S.val.2.symm 0 = Fin.last m := by
        rw [← hzero, S.val.2.symm_apply_apply]
      have hu0 : (S.val.1 0).val = 0 := by rw [← hzero]; exact ha0
      unfold bary extVal kuhnVertex
      simp only [Fin.val_castSucc, Fin.val_zero, Nat.zero_add]
      have h1 : ¬ (1 = 0) := by omega
      have h2 : 1 ≤ m + 1 := by omega
      simp only [dif_neg h1, dif_pos h2, ↓reduceDIte]
      have hidx : (⟨1 - 1, by omega⟩ : Fin (m + 1)) = 0 := rfl
      rw [hidx, hsymm0, hu0]
      have hnotlt : ¬ (m < j.val) := by omega
      simp [hnotlt]
    omega
  · have hpair : S.val.2 ⟨k.val, by omega⟩ < S.val.2 ⟨k.val - 1, by omega⟩ ∧
        S.val.1 (S.val.2 ⟨k.val, by omega⟩) = S.val.1 (S.val.2 ⟨k.val - 1, by omega⟩) := by
      simpa [IsInterior, hk0, hkl] using hnb
    let a := S.val.2 ⟨k.val - 1, by omega⟩
    let b := S.val.2 ⟨k.val, by omega⟩
    have hba : b < a := hpair.1
    have huba : S.val.1 b = S.val.1 a := hpair.2
    have hconsec : a.val = b.val + 1 := by
      by_contra hne
      have hlt : b.val + 1 < a.val := by have : b.val < a.val := hba; omega
      let mid : Fin (m + 1) := ⟨b.val + 1, by omega⟩
      have hbm : b < mid := Fin.lt_def.mpr (by simp [mid])
      have hma : mid < a := Fin.lt_def.mpr (by simp [mid]; exact hlt)
      have hum1 : S.val.1 b = S.val.1 mid := by
        have h1 := S.property.1 hbm.le
        have h2 := S.property.1 hma.le
        rw [← huba] at h2
        exact le_antisymm h1 h2
      have hum2 : S.val.1 mid = S.val.1 a := hum1.symm.trans huba
      have hσ1 := S.property.2 b mid hbm hum1
      have hσ2 := S.property.2 mid a hma hum2
      have hσa : (S.val.2.symm a).val = k.val - 1 := by
        change (S.val.2.symm (S.val.2 ⟨k.val - 1, by omega⟩)).val = k.val - 1
        rw [S.val.2.symm_apply_apply]
      have hσb : (S.val.2.symm b).val = k.val := by
        change (S.val.2.symm (S.val.2 ⟨k.val, by omega⟩)).val = k.val
        rw [S.val.2.symm_apply_apply]
      have : (S.val.2.symm a).val < (S.val.2.symm mid).val := hσ2
      have : (S.val.2.symm mid).val < (S.val.2.symm b).val := hσ1
      omega
    let r : Fin (m + 1) := ⟨b.val + 1, by omega⟩
    obtain ⟨j, hjk, hjc⟩ := hgood r
    have hsp := hsperner (kuhnVertex S.val.1 S.val.2 j)
      (kuhnVertex_mono S.property j) (kuhnVertex_le S.val.1 S.val.2 j)
    rw [hjc] at hsp
    have hbr : bary M (kuhnVertex S.val.1 S.val.2 j) r.castSucc = 0 := by
      have hσa : (S.val.2.symm a).val = k.val - 1 := by
        change (S.val.2.symm (S.val.2 ⟨k.val - 1, by omega⟩)).val = k.val - 1
        rw [S.val.2.symm_apply_apply]
      have hσb : (S.val.2.symm b).val = k.val := by
        change (S.val.2.symm (S.val.2 ⟨k.val, by omega⟩)).val = k.val
        rw [S.val.2.symm_apply_apply]
      have hjne : j.val ≠ k.val := fun hv => hjk (Fin.ext hv)
      unfold bary extVal
      have h1 : ¬ (r.val + 1 = 0) := by omega
      have h2 : r.val + 1 ≤ m + 1 := by simp [r]; omega
      have h3 : ¬ (r.val = 0) := by simp [r]
      have h4 : r.val ≤ m + 1 := by omega
      simp only [Fin.val_castSucc, dif_neg h1, dif_pos h2, dif_neg h3, dif_pos h4]
      have hidx1 : (⟨r.val + 1 - 1, by omega⟩ : Fin (m + 1)) = a := by
        apply Fin.ext; simp [r, hconsec]
      have hidx2 : (⟨r.val - 1, by omega⟩ : Fin (m + 1)) = b := by
        apply Fin.ext; simp [r]
      rw [hidx1, hidx2]
      unfold kuhnVertex
      rw [hσa, hσb, huba]
      split_ifs <;> omega
    omega

/-- Boundary faces on `x_{m+1} = 0` (`k = 0` and `¬ IsInterior S 0`) are in bijection with
`Kuhn m M`. -/
private def bdryEquiv (m M : ℕ) :
    {S : Kuhn (m + 1) M // ¬ IsInterior S 0} ≃ Kuhn m M where
  toFun := fun ⟨S, hnb⟩ =>
    have huM : (S.val.1 (S.val.2 0)).val = M := by
      have hlt : ¬ ((S.val.1 (S.val.2 0)).val < M) := by simpa [IsInterior] using hnb
      have hle := (S.val.1 (S.val.2 0)).isLt
      omega
    have hσ0 : S.val.2 0 = Fin.last m := by
      by_contra hne
      have hlt : S.val.2 0 < Fin.last m := by
        have := (S.val.2 0).isLt
        have : (S.val.2 0).val ≠ m := fun hv => hne (Fin.ext hv)
        exact Fin.lt_def.mpr (by simp; omega)
      have heq : S.val.1 (S.val.2 0) = S.val.1 (Fin.last m) := by
        apply Fin.ext
        have h1 : (S.val.1 (S.val.2 0)).val ≤ (S.val.1 (Fin.last m)).val := S.property.1 hlt.le
        have h2 := (S.val.1 (Fin.last m)).isLt
        omega
      have hσ := S.property.2 (S.val.2 0) (Fin.last m) hlt heq
      rw [S.val.2.symm_apply_apply] at hσ
      exact Fin.not_lt_zero _ hσ
    let u' : Fin m → Fin (M + 1) := fun i => S.val.1 i.castSucc
    have hsucc_lt (j : Fin m) : (S.val.2 j.succ).val < m := by
      have hne : S.val.2 j.succ ≠ Fin.last m := by
        rw [← hσ0]
        intro h
        exact Fin.succ_ne_zero j (S.val.2.injective h)
      have := (S.val.2 j.succ).isLt
      have : (S.val.2 j.succ).val ≠ m := fun hv => hne (Fin.ext hv)
      omega
    have hsymm_pos (i : Fin m) : 0 < (S.val.2.symm i.castSucc).val := by
      have hne : S.val.2.symm i.castSucc ≠ 0 := by
        intro h0
        have := congrArg S.val.2 h0
        rw [S.val.2.apply_symm_apply, hσ0] at this
        exact Fin.castSucc_ne_last i this
      exact Nat.pos_of_ne_zero (fun hv => hne (Fin.ext hv))
    let σ' : Equiv.Perm (Fin m) :=
      { toFun := fun j => ⟨(S.val.2 j.succ).val, hsucc_lt j⟩
        invFun := fun i => ⟨(S.val.2.symm i.castSucc).val - 1, by
          have := (S.val.2.symm i.castSucc).isLt
          have := hsymm_pos i
          omega⟩
        left_inv := fun j => by
          apply Fin.ext
          have h1 : (⟨(S.val.2 j.succ).val, hsucc_lt j⟩ : Fin m).castSucc = S.val.2 j.succ :=
            Fin.ext rfl
          simp [h1]
        right_inv := fun i => by
          apply Fin.ext
          have h1 : (⟨(S.val.2.symm i.castSucc).val - 1, by
              have := (S.val.2.symm i.castSucc).isLt; have := hsymm_pos i; omega⟩ : Fin m).succ =
              S.val.2.symm i.castSucc := by
            apply Fin.ext
            simp
            have := hsymm_pos i
            omega
          simp [h1] }
    ⟨(u', σ'), by
      refine ⟨fun i j hij => S.property.1 (Fin.castSucc_le_castSucc_iff.mpr hij), ?_⟩
      intro i j hij heq
      have hσ := S.property.2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij) heq
      have hi := hsymm_pos i
      have hj := hsymm_pos j
      change (S.val.2.symm j.castSucc).val - 1 < (S.val.2.symm i.castSucc).val - 1
      have : (S.val.2.symm j.castSucc).val < (S.val.2.symm i.castSucc).val := hσ
      omega⟩
  invFun := fun S' =>
    let u : Fin (m + 1) → Fin (M + 1) := Fin.snoc S'.val.1 (Fin.last M)
    let σ : Equiv.Perm (Fin (m + 1)) :=
      { toFun := Fin.cases (Fin.last m) (fun j => (S'.val.2 j).castSucc)
        invFun := Fin.lastCases 0 (fun i => (S'.val.2.symm i).succ)
        left_inv := by
          intro j
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp
          · simp
        right_inv := by
          intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp
          · simp }
    have hK : IsKuhn (m + 1) M u σ := by
      refine ⟨?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro _; exact le_rfl
          · intro _
            simp only [u, Fin.snoc_castSucc, Fin.snoc_last]
            exact Fin.le_last _
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij
            exfalso
            have h1 : m ≤ j'.val := by simpa [Fin.le_def] using hij
            omega
          · intro hij
            simp only [u, Fin.snoc_castSucc]
            exact S'.property.1 (Fin.castSucc_le_castSucc_iff.mp hij)
      · intro i j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij _; exact False.elim (lt_irrefl _ hij)
          · intro _ _
            simp only [σ, Equiv.coe_fn_symm_mk, Fin.lastCases_last, Fin.lastCases_castSucc]
            exact Fin.succ_pos _
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij _
            exfalso
            have h1 : m < j'.val := by simpa [Fin.lt_def] using hij
            omega
          · intro hij heq
            have heq' : S'.val.1 i' = S'.val.1 j' := by simpa [u] using heq
            have hlt' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
            simp only [σ, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc]
            exact Fin.succ_lt_succ_iff.mpr (S'.property.2 i' j' hlt' heq')
    ⟨⟨(u, σ), hK⟩, by
      simp [IsInterior, u, σ]⟩
  left_inv := by
    rintro ⟨S, hnb⟩
    have huM : (S.val.1 (S.val.2 0)).val = M := by
      have hlt : ¬ ((S.val.1 (S.val.2 0)).val < M) := by simpa [IsInterior] using hnb
      have hle := (S.val.1 (S.val.2 0)).isLt
      omega
    have hσ0 : S.val.2 0 = Fin.last m := by
      by_contra hne
      have hlt : S.val.2 0 < Fin.last m := by
        have := (S.val.2 0).isLt
        have : (S.val.2 0).val ≠ m := fun hv => hne (Fin.ext hv)
        exact Fin.lt_def.mpr (by simp; omega)
      have heq : S.val.1 (S.val.2 0) = S.val.1 (Fin.last m) := by
        apply Fin.ext
        have h1 : (S.val.1 (S.val.2 0)).val ≤ (S.val.1 (Fin.last m)).val := S.property.1 hlt.le
        have h2 := (S.val.1 (Fin.last m)).isLt
        omega
      have hσ := S.property.2 (S.val.2 0) (Fin.last m) hlt heq
      rw [S.val.2.symm_apply_apply] at hσ
      exact Fin.not_lt_zero _ hσ
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]
        apply Fin.ext
        rw [← hσ0, huM]
        simp
      · simp
    · apply Equiv.ext
      intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simpa using hσ0.symm
      · apply Fin.ext
        simp
  right_inv := by
    intro S'
    apply Subtype.ext
    apply Prod.ext
    · funext i
      simp
    · apply Equiv.ext
      intro j
      apply Fin.ext
      simp

private lemma bdryEquiv_vertex {m M : ℕ} (S' : Kuhn m M) (j : Fin (m + 1)) :
    kuhnVertex ((bdryEquiv m M).symm S').val.val.1 ((bdryEquiv m M).symm S').val.val.2 j.succ =
      liftLast M (kuhnVertex S'.val.1 S'.val.2 j) := by
  funext i
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · unfold kuhnVertex liftLast bdryEquiv
    simp [Fin.snoc_last]
  · unfold kuhnVertex liftLast bdryEquiv
    simp [Fin.snoc_castSucc]

/-- Sperner's lemma on the Kuhn triangulation of the `(M + 1)`-subdivided standard `n`-simplex:
the number of rainbow Kuhn `n`-simplices is odd. -/
private noncomputable instance instFintypeKuhn (n M : ℕ) : Fintype (Kuhn n M) :=
  Fintype.ofFinite _

private theorem kuhn_sperner_odd : ∀ (n M : ℕ) (c : (Fin n → ℕ) → Fin (n + 1)),
    (∀ p : Fin n → ℕ, Monotone p → (∀ i, p i ≤ M + 1) → 0 < bary M p (c p)) →
    Odd (Finset.univ.filter fun S : Kuhn n M =>
      ∀ r : Fin (n + 1), ∃ k : Fin (n + 1), c (kuhnVertex S.val.1 S.val.2 k) = r).card
  | 0, M, c, _ => by
    classical
    have huniv : (Finset.univ.filter fun S : Kuhn 0 M =>
        ∀ r : Fin 1, ∃ k : Fin 1, c (kuhnVertex S.val.1 S.val.2 k) = r) = Finset.univ := by
      ext S
      simp only [mem_filter, mem_univ, true_and, iff_true]
      intro r
      exact ⟨0, Fin.ext (by omega)⟩
    rw [huniv, Finset.card_univ]
    have hcard : Fintype.card (Kuhn 0 M) = 1 := by
      let _ : Unique (Kuhn 0 M) :=
        { default := ⟨(Fin.elim0, 1), fun i => i.elim0, fun i => i.elim0⟩
          uniq := fun S => by
            apply Subtype.ext
            apply Prod.ext
            · funext i; exact i.elim0
            · apply Equiv.ext; intro i; exact i.elim0 }
      exact Fintype.card_unique
    rw [hcard]
    exact ⟨0, rfl⟩
  | m + 1, M, c, hsperner => by
    classical
    let isRainbow (S : Kuhn (m + 1) M) : Prop :=
      ∀ r : Fin (m + 2), ∃ k : Fin (m + 2), c (kuhnVertex S.val.1 S.val.2 k) = r
    let goodPair (p : Kuhn (m + 1) M × Fin (m + 2)) : Prop :=
      ∀ r : Fin (m + 1), ∃ j : Fin (m + 2), j ≠ p.2 ∧
        c (kuhnVertex p.1.val.1 p.1.val.2 j) = r.castSucc
    let P : Finset (Kuhn (m + 1) M × Fin (m + 2)) := Finset.univ.filter goodPair
    let Pint := P.filter fun p => IsInterior p.1 p.2
    let Pbdry := P.filter fun p => ¬ IsInterior p.1 p.2
    -- Parity of P equals parity of rainbow simplices by summing over S
    have hP_sum : P.card = ∑ S : Kuhn (m + 1) M,
        (Finset.univ.filter fun k : Fin (m + 2) => goodPair (S, k)).card := by
      have h1 : P = (Finset.univ : Finset (Kuhn (m + 1) M)).biUnion
          (fun S => (Finset.univ.filter fun k : Fin (m + 2) => goodPair (S, k)).map
            ⟨fun k => (S, k), fun _ _ h => congrArg Prod.snd h⟩) := by
        ext ⟨S, k⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · intro h; exact ⟨S, k, h, rfl⟩
        · rintro ⟨S', k', h, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact h
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun S _ => Finset.card_map _
      · intro S₁ _ S₂ _ hne
        exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
          simp only [Finset.mem_map] at hx1 hx2
          obtain ⟨k₁, _, rfl⟩ := hx1
          obtain ⟨k₂, _, heq⟩ := hx2
          exact hne (congrArg Prod.fst heq).symm
    have hP_mod : P.card % 2 = (Finset.univ.filter isRainbow).card % 2 := by
      rw [hP_sum, Finset.sum_nat_mod]
      have hterm : ∀ S ∈ (Finset.univ : Finset (Kuhn (m + 1) M)),
          (Finset.univ.filter fun k : Fin (m + 2) => goodPair (S, k)).card % 2 =
            if isRainbow S then 1 else 0 := fun S _ =>
        card_goodFace_mod_two (fun k => c (kuhnVertex S.val.1 S.val.2 k))
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
    -- Pint has even cardinality via pivotRaw
    have hPint_even : Even Pint.card := by
      let piv : Kuhn (m + 1) M × Fin (m + 2) → Kuhn (m + 1) M × Fin (m + 2) :=
        fun p => if h : IsInterior p.1 p.2 then pivotRaw p.1 p.2 h else p
      refine even_card_of_involution Pint piv ?_ ?_ ?_
      · intro p hp
        have hpP : p ∈ P := (mem_filter.mp hp).1
        have hpI : IsInterior p.1 p.2 := (mem_filter.mp hp).2
        have hgp : goodPair p := (mem_filter.mp hpP).2
        have hpiv : piv p = pivotRaw p.1 p.2 hpI := dif_pos hpI
        rw [hpiv]
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, pivotRaw_isInterior p.1 p.2 hpI⟩
        intro r
        obtain ⟨j, hjp, hjc⟩ := hgp r
        have hv : kuhnVertex p.1.val.1 p.1.val.2 j ∈ faceVerts p.1 p.2 :=
          mem_image.mpr ⟨j, mem_erase.mpr ⟨hjp, mem_univ _⟩, rfl⟩
        rw [← pivotRaw_faceVerts p.1 p.2 hpI] at hv
        obtain ⟨j', hj', hjv⟩ := mem_image.mp hv
        exact ⟨j', (mem_erase.mp hj').1, hjv.symm ▸ hjc⟩
      · intro p hp
        have hpI : IsInterior p.1 p.2 := (mem_filter.mp hp).2
        have hpI' : IsInterior (pivotRaw p.1 p.2 hpI).1 (pivotRaw p.1 p.2 hpI).2 :=
          pivotRaw_isInterior p.1 p.2 hpI
        dsimp only [piv]
        rw [dif_pos hpI, dif_pos hpI']
        exact pivotRaw_invol p.1 p.2 hpI
      · intro p hp
        have hpI : IsInterior p.1 p.2 := (mem_filter.mp hp).2
        dsimp only [piv]
        rw [dif_pos hpI]
        exact pivotRaw_ne p.1 p.2 hpI
    -- Define the induced Sperner coloring on Fin m → ℕ
    have hlast_ne (q : Fin m → ℕ) (hm : Monotone q) (hb : ∀ i, q i ≤ M + 1) :
        c (liftLast M q) ≠ Fin.last (m + 1) := by
      intro heq
      have hsp := hsperner (liftLast M q) (liftLast_mono hm hb) (liftLast_le hb)
      rw [heq, bary_liftLast_last] at hsp
      exact lt_irrefl 0 hsp
    let c' : (Fin m → ℕ) → Fin (m + 1) := fun q =>
      if h : (c (liftLast M q)).val < m + 1 then ⟨(c (liftLast M q)).val, h⟩ else 0
    have hc'_cast (q : Fin m → ℕ) (hm : Monotone q) (hb : ∀ i, q i ≤ M + 1) :
        (c' q).castSucc = c (liftLast M q) := by
      have hne := hlast_ne q hm hb
      have hlt : (c (liftLast M q)).val < m + 1 := by
        have := (c (liftLast M q)).isLt
        have : (c (liftLast M q)).val ≠ m + 1 := fun hv => hne (Fin.ext hv)
        omega
      apply Fin.ext
      simp only [Fin.val_castSucc, c', dif_pos hlt]
    have hsperner' : ∀ q : Fin m → ℕ, Monotone q → (∀ i, q i ≤ M + 1) → 0 < bary M q (c' q) := by
      intro q hm hb
      rw [← bary_liftLast_castSucc q (c' q), hc'_cast q hm hb]
      exact hsperner (liftLast M q) (liftLast_mono hm hb) (liftLast_le hb)
    let Rprev : Finset (Kuhn m M) := Finset.univ.filter fun S' =>
      ∀ r : Fin (m + 1), ∃ j : Fin (m + 1), c' (kuhnVertex S'.val.1 S'.val.2 j) = r
    have hRprev_odd : Odd Rprev.card := kuhn_sperner_odd m M c' hsperner'
    -- Bijection between Rprev and Pbdry via (bdryEquiv m M).symm
    have hcard_eq : Rprev.card = Pbdry.card := by
      refine Finset.card_bij (fun S' _ => (((bdryEquiv m M).symm S').val, (0 : Fin (m + 2))))
        ?_ ?_ ?_
      · intro S' hS'
        have hrain' : ∀ r : Fin (m + 1), ∃ j : Fin (m + 1),
            c' (kuhnVertex S'.val.1 S'.val.2 j) = r := (mem_filter.mp hS').2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
          ((bdryEquiv m M).symm S').property⟩
        intro r
        obtain ⟨j, hj⟩ := hrain' r
        refine ⟨j.succ, Fin.succ_ne_zero j, ?_⟩
        rw [bdryEquiv_vertex S' j, ← hc'_cast (kuhnVertex S'.val.1 S'.val.2 j)
          (kuhnVertex_mono S'.property j) (kuhnVertex_le S'.val.1 S'.val.2 j), hj]
      · intro S₁ _ S₂ _ heq
        have h1 : ((bdryEquiv m M).symm S₁) = ((bdryEquiv m M).symm S₂) :=
          Subtype.ext (congrArg Prod.fst heq)
        exact (bdryEquiv m M).symm.injective h1
      · intro p hp
        have hpP : p ∈ P := (mem_filter.mp hp).1
        have hpnb : ¬ IsInterior p.1 p.2 := (mem_filter.mp hp).2
        have hgp : goodPair p := (mem_filter.mp hpP).2
        have hk0 : p.2.val = 0 := by
          by_contra hne
          exact not_goodFace_of_boundary_ne_zero c hsperner p.1 p.2 hpnb hne hgp
        have hp2 : p.2 = 0 := Fin.ext hk0
        have hpnb0 : ¬ IsInterior p.1 0 := hp2 ▸ hpnb
        let S' : Kuhn m M := bdryEquiv m M ⟨p.1, hpnb0⟩
        have hback : ((bdryEquiv m M).symm S').val = p.1 := by
          have := (bdryEquiv m M).symm_apply_apply ⟨p.1, hpnb0⟩
          exact congrArg Subtype.val this
        refine ⟨S', mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext hback hp2.symm⟩
        intro r
        obtain ⟨j, hjne, hjc⟩ := hgp r
        have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun hv => hjne (Fin.ext (hv.trans hk0.symm)))
        let j' : Fin (m + 1) := ⟨j.val - 1, by omega⟩
        have hj_eq : j = j'.succ := Fin.ext (by simp [j']; omega)
        refine ⟨j', ?_⟩
        apply Fin.castSucc_injective (m + 1)
        rw [hc'_cast (kuhnVertex S'.val.1 S'.val.2 j')
          (kuhnVertex_mono S'.property j') (kuhnVertex_le S'.val.1 S'.val.2 j'),
          ← bdryEquiv_vertex S' j', hback, ← hj_eq, hjc]
    have hsplit : P.card = Pint.card + Pbdry.card := by
      dsimp only [Pint, Pbdry]
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1
      ext x
      by_cases h : IsInterior x.1 x.2 <;> simp [h]
    obtain ⟨t, ht⟩ := hPint_even
    obtain ⟨u, hu⟩ := hRprev_odd
    rw [Nat.odd_iff, ← hP_mod, hsplit, ← hcard_eq, ht, hu]
    omega

end KuhnSperner

section BrouwerSimplex

/-- The standard `n`-simplex in `Fin (n + 1) → ℝ`. -/
private def StdSimplex (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1}

private lemma isCompact_stdSimplex (n : ℕ) : IsCompact (StdSimplex n) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : StdSimplex n ⊆ Set.univ.pi fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1 := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    have hle : x i ≤ ∑ v : Fin (n + 1), x v :=
      Finset.single_le_sum (fun v _ => hx.1 v) (Finset.mem_univ i)
    linarith [hx.2]
  have hclosed : IsClosed (StdSimplex n) := by
    have h1 : IsClosed {x : Fin (n + 1) → ℝ | ∀ v, 0 ≤ x v} := by
      have : {x : Fin (n + 1) → ℝ | ∀ v, 0 ≤ x v} = ⋂ v : Fin (n + 1), {x | 0 ≤ x v} := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    have h2 : IsClosed {x : Fin (n + 1) → ℝ | ∑ v, x v = 1} :=
      isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed hsub

/-- Real coordinates in `StdSimplex n` of a monotone grid point `p : Fin n → ℕ`. -/
private noncomputable def gridToSimplex (M : ℕ) {n : ℕ} (p : Fin n → ℕ) : Fin (n + 1) → ℝ :=
  fun i => (bary M p i : ℝ) / (M + 1 : ℝ)

private lemma gridToSimplex_mem {M n : ℕ} {p : Fin n → ℕ}
    (hm : Monotone p) (hb : ∀ i, p i ≤ M + 1) : gridToSimplex M p ∈ StdSimplex n := by
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
  unfold gridToSimplex
  rw [← Finset.sum_div]
  have hsum : (∑ i : Fin (n + 1), (bary M p i : ℝ)) = (M + 1 : ℝ) := by
    exact_mod_cast sum_bary hm hb
  rw [hsum, div_self (by positivity)]

private lemma kuhnVertex_bary_dist {n M : ℕ} (S : Kuhn n M) (k : Fin (n + 1)) (i : Fin (n + 1)) :
    |gridToSimplex M (kuhnVertex S.val.1 S.val.2 k) i -
      gridToSimplex M (kuhnVertex S.val.1 S.val.2 0) i| ≤ 1 / (M + 1 : ℝ) := by
  unfold gridToSimplex
  rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < (M + 1 : ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hext (r : ℕ) :
      extVal M (kuhnVertex S.val.1 S.val.2 0) r ≤ extVal M (kuhnVertex S.val.1 S.val.2 k) r ∧
      extVal M (kuhnVertex S.val.1 S.val.2 k) r ≤ extVal M (kuhnVertex S.val.1 S.val.2 0) r + 1 := by
    by_cases h0 : r = 0
    · simp [extVal, h0]
    · by_cases h1 : r ≤ n
      · simp only [extVal, dif_neg h0, dif_pos h1, kuhnVertex, Fin.val_zero, Nat.not_lt_zero,
          ↓reduceIte, add_zero]
        split_ifs <;> omega
      · simp [extVal, h0, h1]
  have hmono0 := extVal_mono (kuhnVertex_mono S.property 0) (kuhnVertex_le S.val.1 S.val.2 0)
    (show i.val ≤ i.val + 1 by omega)
  have hmonok := extVal_mono (kuhnVertex_mono S.property k) (kuhnVertex_le S.val.1 S.val.2 k)
    (show i.val ≤ i.val + 1 by omega)
  have h1 := hext i.val
  have h2 := hext (i.val + 1)
  unfold bary
  have hcastk : ((extVal M (kuhnVertex S.val.1 S.val.2 k) (i.val + 1) -
      extVal M (kuhnVertex S.val.1 S.val.2 k) i.val : ℕ) : ℝ) =
      (extVal M (kuhnVertex S.val.1 S.val.2 k) (i.val + 1) : ℝ) -
      (extVal M (kuhnVertex S.val.1 S.val.2 k) i.val : ℝ) := Nat.cast_sub hmonok
  have hcast0 : ((extVal M (kuhnVertex S.val.1 S.val.2 0) (i.val + 1) -
      extVal M (kuhnVertex S.val.1 S.val.2 0) i.val : ℕ) : ℝ) =
      (extVal M (kuhnVertex S.val.1 S.val.2 0) (i.val + 1) : ℝ) -
      (extVal M (kuhnVertex S.val.1 S.val.2 0) i.val : ℝ) := Nat.cast_sub hmono0
  rw [hcastk, hcast0, abs_le]
  have h1a : (extVal M (kuhnVertex S.val.1 S.val.2 0) i.val : ℝ) ≤
      (extVal M (kuhnVertex S.val.1 S.val.2 k) i.val : ℝ) := by exact_mod_cast h1.1
  have h1b : (extVal M (kuhnVertex S.val.1 S.val.2 k) i.val : ℝ) ≤
      (extVal M (kuhnVertex S.val.1 S.val.2 0) i.val : ℝ) + 1 := by exact_mod_cast h1.2
  have h2a : (extVal M (kuhnVertex S.val.1 S.val.2 0) (i.val + 1) : ℝ) ≤
      (extVal M (kuhnVertex S.val.1 S.val.2 k) (i.val + 1) : ℝ) := by exact_mod_cast h2.1
  have h2b : (extVal M (kuhnVertex S.val.1 S.val.2 k) (i.val + 1) : ℝ) ≤
      (extVal M (kuhnVertex S.val.1 S.val.2 0) (i.val + 1) : ℝ) + 1 := by exact_mod_cast h2.2
  constructor <;> linarith

/-- Brouwer's fixed point theorem on the standard `n`-simplex `StdSimplex n`. -/
private theorem brouwer_stdSimplex (n : ℕ) (f : ↥(StdSimplex n) → ↥(StdSimplex n))
    (hf : Continuous f) : ∃ x : ↥(StdSimplex n), f x = x := by
  classical
  -- For each M, build a Sperner coloring and pick a rainbow Kuhn simplex S M
  have hexS (M : ℕ) : ∃ S : Kuhn n M, ∀ i : Fin (n + 1), ∃ k : Fin (n + 1),
      (f ⟨gridToSimplex M (kuhnVertex S.val.1 S.val.2 k),
          gridToSimplex_mem (kuhnVertex_mono S.property k) (kuhnVertex_le S.val.1 S.val.2 k)⟩).val i ≤
        gridToSimplex M (kuhnVertex S.val.1 S.val.2 k) i := by
    have hchoice (p : Fin n → ℕ) (hm : Monotone p) (hb : ∀ i, p i ≤ M + 1) :
        ∃ i : Fin (n + 1), 0 < bary M p i ∧
          (f ⟨gridToSimplex M p, gridToSimplex_mem hm hb⟩).val i ≤ gridToSimplex M p i := by
      by_contra hall
      push Not at hall
      let x : ↥(StdSimplex n) := ⟨gridToSimplex M p, gridToSimplex_mem hm hb⟩
      have hle : ∀ i : Fin (n + 1), x.val i ≤ (f x).val i := by
        intro i
        by_cases hpos : 0 < bary M p i
        · exact (hall i hpos).le
        · have hz : bary M p i = 0 := by omega
          have hx0 : x.val i = 0 := by simp [x, gridToSimplex, hz]
          rw [hx0]
          exact (f x).property.1 i
      have hex_pos : ∃ i : Fin (n + 1), 0 < bary M p i := by
        by_contra hno
        push Not at hno
        have h0 : ∑ i : Fin (n + 1), bary M p i = 0 :=
          Finset.sum_eq_zero fun i _ => by have := hno i; omega
        have hs := sum_bary hm hb
        omega
      obtain ⟨i₀, hi₀⟩ := hex_pos
      have hstrict : ∑ i : Fin (n + 1), x.val i < ∑ i : Fin (n + 1), (f x).val i :=
        Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ i₀, hall i₀ hi₀⟩
      rw [x.property.2, (f x).property.2] at hstrict
      exact lt_irrefl 1 hstrict
    let c : (Fin n → ℕ) → Fin (n + 1) := fun p =>
      if h : Monotone p ∧ ∀ i, p i ≤ M + 1 then (hchoice p h.1 h.2).choose else 0
    have hsperner : ∀ p : Fin n → ℕ, Monotone p → (∀ i, p i ≤ M + 1) → 0 < bary M p (c p) := by
      intro p hm hb
      have hspec := (hchoice p hm hb).choose_spec
      simpa [c, hm, hb] using hspec.1
    have hodd := kuhn_sperner_odd n M c hsperner
    have hpos : 0 < (Finset.univ.filter fun S : Kuhn n M =>
        ∀ r : Fin (n + 1), ∃ k : Fin (n + 1), c (kuhnVertex S.val.1 S.val.2 k) = r).card := by
      obtain ⟨t, ht⟩ := hodd
      omega
    obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
    refine ⟨S, fun i => ?_⟩
    obtain ⟨k, hk⟩ := (mem_filter.mp hS).2 i
    refine ⟨k, ?_⟩
    have hm := kuhnVertex_mono S.property k
    have hb := kuhnVertex_le S.val.1 S.val.2 k
    have hspec := (hchoice (kuhnVertex S.val.1 S.val.2 k) hm hb).choose_spec.2
    have hck : (hchoice (kuhnVertex S.val.1 S.val.2 k) hm hb).choose = i := by
      simpa [c, hm, hb] using hk
    simpa [hck] using hspec
  choose S hS using hexS
  let xSeq : ℕ → Fin (n + 1) → ℝ := fun M => gridToSimplex M (kuhnVertex (S M).val.1 (S M).val.2 0)
  have hxmem (M : ℕ) : xSeq M ∈ StdSimplex n :=
    gridToSimplex_mem (kuhnVertex_mono (S M).property 0) (kuhnVertex_le (S M).val.1 (S M).val.2 0)
  obtain ⟨x, hx, φ, hφ_mono, hφ_lim⟩ := (isCompact_stdSimplex n).tendsto_subseq hxmem
  refine ⟨⟨x, hx⟩, ?_⟩
  have hle_coord (i : Fin (n + 1)) : (f ⟨x, hx⟩).val i ≤ x i := by
    choose kIdx hkIdx using fun M => hS M i
    let ySeq : ℕ → ↥(StdSimplex n) := fun t =>
      ⟨gridToSimplex (φ t) (kuhnVertex (S (φ t)).val.1 (S (φ t)).val.2 (kIdx (φ t))),
        gridToSimplex_mem (kuhnVertex_mono (S (φ t)).property _)
          (kuhnVertex_le (S (φ t)).val.1 (S (φ t)).val.2 _)⟩
    have hy_lim : Tendsto (fun t => (ySeq t).val) atTop (𝓝 x) := by
      rw [tendsto_pi_nhds]
      intro j
      have hxj : Tendsto (fun t => xSeq (φ t) j) atTop (𝓝 (x j)) :=
        (tendsto_pi_nhds.mp hφ_lim) j
      have hdiff : Tendsto (fun t => (ySeq t).val j - xSeq (φ t) j) atTop (𝓝 0) := by
        have hzero : Tendsto (fun t : ℕ => (1 : ℝ) / ((φ t : ℝ) + 1)) atTop (𝓝 0) := by
          have hinf : Tendsto (fun t : ℕ => (φ t : ℝ) + 1) atTop atTop :=
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
          exact tendsto_const_nhds.div_atTop hinf
        refine squeeze_zero_norm (fun t => ?_) hzero
        simpa [Real.norm_eq_abs, ySeq, xSeq] using kuhnVertex_bary_dist (S (φ t)) (kIdx (φ t)) j
      simpa using hdiff.add hxj
    have hy_sub : Tendsto ySeq atTop (𝓝 ⟨x, hx⟩) := tendsto_subtype_rng.mpr hy_lim
    have hfy_lim : Tendsto (fun t => (f (ySeq t)).val i) atTop (𝓝 ((f ⟨x, hx⟩).val i)) :=
      ((continuous_apply i).comp (continuous_subtype_val.comp hf)).continuousAt.tendsto.comp hy_sub
    have hyi_lim : Tendsto (fun t => (ySeq t).val i) atTop (𝓝 (x i)) :=
      (tendsto_pi_nhds.mp hy_lim) i
    exact le_of_tendsto_of_tendsto hfy_lim hyi_lim (Eventually.of_forall fun t => hkIdx (φ t))
  apply Subtype.ext
  funext i
  have hsum_eq : ∑ j : Fin (n + 1), (f ⟨x, hx⟩).val j = ∑ j : Fin (n + 1), x j := by
    rw [(f ⟨x, hx⟩).property.2, hx.2]
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle_coord j)).mp hsum_eq i (Finset.mem_univ i)

end BrouwerSimplex

end OMA.P_mo_240401_R1_H2

theorem OMA.solution : OMA.R_mo_240401_R1.H2 := by
  intro n m X hPure ⟨e⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hsX, hscard⟩ := hPure.2.2.2.1
  have hle : n + 1 ≤ m := by
    have h1 : s.card ≤ Fintype.card (Fin m) := Finset.card_le_univ s
    rw [hscard, Fintype.card_fin] at h1
    exact h1
  have hm : m = n + 1 := by omega
  subst hm
  have hsuniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hscard)
  have hXall : ∀ t : Finset (Fin (n + 1)), X t := fun t =>
    hPure.2.2.1 t s (hsuniv ▸ Finset.subset_univ t) hsX
  have hreal_eq : OMA.S_mo_240401.realization X = OMA.P_mo_240401_R1_H2.StdSimplex n := by
    ext x
    simp [OMA.S_mo_240401.realization, OMA.P_mo_240401_R1_H2.StdSimplex, hXall]
  let e' : ↥(OMA.P_mo_240401_R1_H2.StdSimplex n) ≃ₜ OMA.S_mo_240401.Sphere n :=
    (Homeomorph.setCongr hreal_eq.symm).trans e
  let antipodal : OMA.S_mo_240401.Sphere n → OMA.S_mo_240401.Sphere n := fun p =>
    ⟨-p.val, by
      have hp : ‖p.val‖ = 1 := by
        have h := p.property
        simp only [Metric.mem_sphere, dist_zero_right] at h
        exact h
      simp [hp]⟩
  have hant_cont : Continuous antipodal :=
    (continuous_neg.comp continuous_subtype_val).subtype_mk _
  let f : ↥(OMA.P_mo_240401_R1_H2.StdSimplex n) → ↥(OMA.P_mo_240401_R1_H2.StdSimplex n) :=
    fun x => e'.symm (antipodal (e' x))
  have hf_cont : Continuous f := e'.symm.continuous.comp (hant_cont.comp e'.continuous)
  obtain ⟨x, hx⟩ := OMA.P_mo_240401_R1_H2.brouwer_stdSimplex n f hf_cont
  have hfix : antipodal (e' x) = e' x := by
    have := congrArg e' hx
    simpa [f] using this
  have hneg : -(e' x).val = (e' x).val := congrArg Subtype.val hfix
  have hzero : (e' x).val = 0 := by
    have h2 : (2 : ℝ) • (e' x).val = 0 := by
      rw [two_smul]
      calc (e' x).val + (e' x).val = -(e' x).val + (e' x).val := by rw [hneg]
        _ = 0 := neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnorm : ‖(e' x).val‖ = 1 := by
    have h := (e' x).property
    simp only [Metric.mem_sphere, dist_zero_right] at h
    exact h
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm
