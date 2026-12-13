import OMAStatements.S_mo_480604
import Mathlib

/-!
# Terminal insertions and disjoint longest subsequences

Write A, B, K for the maximum sizes of an increasing subsequence, a decreasing
subsequence, and their union. Sam Hopkins observed that opposite monotone
subsequences share at most one position. In the source discussion user45564
identified the equivalent skew-merged deficit criterion. We prove the indicator
of disjoint optima equals 1 + K - A - B.

Insert one terminal value of any rank and standardize. Each of K, A, B rises by
zero or one. Its increase is the indicator that every optimum uses the inserted
position. The signed sum of these three indicators gives the change of the
success indicator. Averaging over the insertion bijection gives an exact
recurrence for the desired proportion, with initial value one. The two open
estimates concern the sign and cumulative mass of these insertion frequencies.

Source discussion: https://mathoverflow.net/questions/480604
-/

namespace OMA.R_mo_480604_R1

open OMA.S_mo_480604 Filter
open scoped BigOperators Topology Classical

private lemma one_common {n : ℕ} {σ : Equiv.Perm (Fin n)} {a b : Finset (Fin n)}
    (ha : StrictMonoOn σ (a : Set _)) (hb : StrictAntiOn σ (b : Set _)) :
    (a ∩ b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hia,hib⟩ := Finset.mem_inter.mp hi
  obtain ⟨hja,hjb⟩ := Finset.mem_inter.mp hj
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((ha hia hja h).asymm (hb hib hjb h))
  · exact h
  · exact False.elim ((ha hja hia h).asymm (hb hjb hib h))

private lemma defect {n : ℕ} (σ : Equiv.Perm (Fin n))
    (I D : Finset (Finset (Fin n)))
    (hI : ∀ s, s ∈ I ↔ StrictMonoOn σ (s : Set _))
    (hD : ∀ s, s ∈ D ↔ StrictAntiOn σ (s : Set _)) :
    let A := I.sup Finset.card
    let B := D.sup Finset.card
    let K := (I ×ˢ D).sup fun x => (x.1 ∪ x.2).card
    (if hasDisjointLongest σ then (1 : ℤ) else 0) = 1 + (K : ℤ) - A - B := by
  classical
  dsimp only
  have i0 : I.Nonempty := ⟨∅, (hI _).2 (by intro x hx; simp at hx)⟩
  have d0 : D.Nonempty := ⟨∅, (hD _).2 (by intro x hx; simp at hx)⟩
  obtain ⟨i,hi,ei⟩ := Finset.exists_mem_eq_sup I i0 Finset.card
  obtain ⟨d,hd,ed⟩ := Finset.exists_mem_eq_sup D d0 Finset.card
  obtain ⟨⟨s,t⟩,hst,ek⟩ := Finset.exists_mem_eq_sup (I ×ˢ D) (i0.product d0)
    (fun x => (x.1 ∪ x.2).card)
  obtain ⟨hs,ht⟩ := Finset.mem_product.mp hst
  have si : s.card ≤ I.sup Finset.card := Finset.le_sup hs
  have td : t.card ≤ D.sup Finset.card := Finset.le_sup ht
  have ll (a : Finset (Fin n)) (ha : a ∈ I) (b : Finset (Fin n)) (hb : b ∈ D) : (a ∪ b).card ≤ (I ×ˢ D).sup (fun x => (x.1 ∪ x.2).card) :=
    Finset.le_sup (f := fun x => (x.1 ∪ x.2).card) (b := (a,b)) (Finset.mem_product.mpr ⟨ha,hb⟩)
  have small := one_common ((hI _).1 hi) ((hD _).1 hd)
  have lower := ll i hi d hd
  have u := Finset.card_union_add_card_inter i d
  have v := Finset.card_union_add_card_inter s t
  dsimp only at ek
  split_ifs with h
  · obtain ⟨a,b,hab,ha,hb,hA,hB⟩ := h
    have al := hA i ((hI _).1 hi)
    have bl := hB d ((hD _).1 hd)
    have lb := ll a ((hI _).2 ha) b ((hD _).2 hb)
    rw [Finset.card_union_of_disjoint hab] at lb
    omega
  · have neq : (s ∪ t).card ≠ i.card + d.card := by
      intro he
      have ds : Disjoint s t := Finset.card_union_eq_card_add_card.mp (by omega)
      apply h
      refine ⟨s,t,ds,(hI s).1 hs,(hD t).1 ht,?_,?_⟩
      · intro a ha
        have : a.card ≤ I.sup Finset.card := Finset.le_sup ((hI _).2 ha)
        omega
      · intro b hb
        have : b.card ≤ D.sup Finset.card := Finset.le_sup ((hD _).2 hb)
        omega
    omega

private lemma insert_bijective (n : ℕ) :
    Function.Bijective (fun x : Fin (n+1) × Equiv.Perm (Fin n) =>
      (finSuccEquiv' (Fin.last n)).trans ((Equiv.optionCongr x.2).trans (finSuccEquiv' x.1).symm)) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · rintro ⟨v,σ⟩ ⟨w,τ⟩ h
    have hlast := DFunLike.congr_fun h (Fin.last n)
    simp at hlast
    subst w
    congr 1
    apply Equiv.ext
    intro i
    have he := DFunLike.congr_fun h i.castSucc
    simpa [finSuccEquiv'_last_apply_castSucc] using he
  · simp [Fintype.card_perm, Nat.factorial_succ]

private lemma prefix_map {n : ℕ} (s : Finset (Fin (n+1))) :
    ((Finset.univ.filter fun i : Fin n => i.castSucc ∈ s).map Fin.castSuccEmb) =
      s.erase (Fin.last n) := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp
  · simp [Fin.castSuccEmb_apply, Fin.castSucc_ne_last]

/-- Inserting a terminal value preserves all comparisons among old positions.
For each of the three types of subsequences, its rank stays put or rises by one. -/
private lemma rank_step {n : ℕ} (v : Fin (n+1)) (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin (n+1))) (he : ∀ i : Fin n, τ i.castSucc = v.succAbove (σ i))
    (family : (m : ℕ) → Equiv.Perm (Fin m) → Finset (Finset (Fin m)))
    (k : ℕ)
    (hf : ∀ m (π : Equiv.Perm (Fin m)) (s : Finset (Fin m)), s ∈ family m π ↔
      ∃ a b : Finset (Fin m), StrictMonoOn π (a : Set _) ∧ StrictAntiOn π (b : Set _) ∧
        s = (if k = 0 then a else if k = 1 then b else a ∪ b)) :
    (family n σ).sup Finset.card ≤ (family (n+1) τ).sup Finset.card ∧
    (family (n+1) τ).sup Finset.card ≤ (family n σ).sup Finset.card + 1 := by
  classical
  let up (s : Finset (Fin n)) := s.map Fin.castSuccEmb
  let dn (s : Finset (Fin (n+1))) := Finset.univ.filter fun i : Fin n => i.castSucc ∈ s
  have upI {a : Finset (Fin n)} (h : StrictMonoOn σ (a : Set _)) :
      StrictMonoOn τ (up a : Set _) := by
    intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    change τ i.castSucc < τ j.castSucc
    rw [he,he]
    exact v.succAboveOrderEmb.strictMono (h hi hj (by exact_mod_cast hxy))
  have upD {a : Finset (Fin n)} (h : StrictAntiOn σ (a : Set _)) :
      StrictAntiOn τ (up a : Set _) := by
    intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    change τ j.castSucc < τ i.castSucc
    rw [he,he]
    exact v.succAboveOrderEmb.strictMono (h hi hj (by exact_mod_cast hxy))
  have dnI {a : Finset (Fin (n+1))} (h : StrictMonoOn τ (a : Set _)) :
      StrictMonoOn σ (dn a : Set _) := by
    intro i hi j hj hij
    have hh := h (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (Fin.castSucc_lt_castSucc_iff.mpr hij)
    rw [he,he] at hh
    exact v.succAboveOrderEmb.lt_iff_lt.mp hh
  have dnD {a : Finset (Fin (n+1))} (h : StrictAntiOn τ (a : Set _)) :
      StrictAntiOn σ (dn a : Set _) := by
    intro i hi j hj hij
    have hh := h (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (Fin.castSucc_lt_castSucc_iff.mpr hij)
    rw [he,he] at hh
    exact v.succAboveOrderEmb.lt_iff_lt.mp hh
  constructor
  · apply Finset.sup_le
    intro s hs
    obtain ⟨a,b,ha,hb,rfl⟩ := (hf _ _ _).mp hs
    have mem := (hf _ τ _).mpr ⟨up a,up b,upI ha,upD hb,rfl⟩
    have bound := Finset.le_sup (f := Finset.card) mem
    split_ifs at * <;> simpa [up, ← Finset.map_union] using bound
  · apply Finset.sup_le
    intro s hs
    obtain ⟨a,b,ha,hb,es⟩ := (hf _ _ _).mp hs
    have ud : dn (a ∪ b) = dn a ∪ dn b := by ext; simp [dn]
    have mem : dn s ∈ family n σ := (hf _ _ _).mpr ⟨dn a,dn b,dnI ha,dnD hb,by
      rw [es]; split_ifs <;> simp [ud]⟩
    have bound := Finset.le_sup (f := Finset.card) mem
    have ce := congrArg Finset.card (prefix_map s)
    have de : (dn s).card = (s.erase (Fin.last n)).card := by simpa [dn] using ce
    by_cases hm : Fin.last n ∈ s
    · have := Finset.card_erase_add_one hm
      omega
    · rw [Finset.erase_eq_of_notMem hm] at de
      omega

private lemma signed_step {n : ℕ} (v : Fin (n+1)) (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin (n+1))) (he : ∀ i : Fin n, τ i.castSucc = v.succAbove (σ i))
    (F : ℕ → (m : ℕ) → Equiv.Perm (Fin m) → Finset (Finset (Fin m)))
    (hf : ∀ k m (π : Equiv.Perm (Fin m)) s, s ∈ F k m π ↔
      ∃ a b : Finset (Fin m), StrictMonoOn π (a : Set _) ∧ StrictAntiOn π (b : Set _) ∧
        s = (if k = 0 then a else if k = 1 then b else a ∪ b)) :
    let gain := fun k => if (F k n σ).sup Finset.card < (F k (n+1) τ).sup Finset.card
                         then (1 : ℤ) else 0
    (if hasDisjointLongest τ then (1 : ℤ) else 0) -
      (if hasDisjointLongest σ then (1 : ℤ) else 0) = gain 2 - gain 0 - gain 1 := by
  classical
  have stat (m : ℕ) (π : Equiv.Perm (Fin m)) :
      (if hasDisjointLongest π then (1 : ℤ) else 0) =
        1 + (↑((F 2 m π).sup Finset.card) : ℤ) - (F 0 m π).sup Finset.card - (F 1 m π).sup Finset.card := by
    have mi (s : Finset (Fin m)) : s ∈ F 0 m π ↔ StrictMonoOn π (s : Set _) := by
      rw [hf]; simp only [ite_true]
      constructor
      · rintro ⟨a,b,ha,hb,rfl⟩; exact ha
      · intro h
        exact ⟨s,∅,h,by intro x hx; simp at hx,rfl⟩
    have md (s : Finset (Fin m)) : s ∈ F 1 m π ↔ StrictAntiOn π (s : Set _) := by
      rw [hf]; simp only [one_ne_zero, ite_false, ite_true]
      constructor
      · rintro ⟨a,b,ha,hb,rfl⟩; exact hb
      · intro h; exact ⟨∅,s,by intro x hx; simp at hx,h,rfl⟩
    have eqK : F 2 m π = ((F 0 m π) ×ˢ (F 1 m π)).image (fun x => x.1 ∪ x.2) := by
      ext s
      simp only [hf 2, OfNat.ofNat_ne_zero, ite_false, Finset.mem_image,
        Prod.exists, Finset.mem_product, mi, md]
      constructor
      · rintro ⟨a,b,ha,hb,e⟩; exact ⟨a,b,⟨ha,hb⟩,e.symm⟩
      · rintro ⟨a,b,⟨ha,hb⟩,e⟩; exact ⟨a,b,ha,hb,e.symm⟩
    rw [eqK,Finset.sup_image]
    exact defect π _ _ mi md
  have dif (k : ℕ) :
      (if (F k n σ).sup Finset.card < (F k (n+1) τ).sup Finset.card then (1 : ℤ) else 0) =
        (↑((F k (n+1) τ).sup Finset.card) : ℤ) - (F k n σ).sup Finset.card := by
    obtain ⟨hl,hu⟩ := rank_step v σ τ he (F k) k (hf k)
    split_ifs <;> omega
  dsimp only
  rw [stat,stat,dif,dif,dif]
  ring

private lemma average_step {n : ℕ}
    (insert : Fin (n+1) × Equiv.Perm (Fin n) → Equiv.Perm (Fin (n+1)))
    (hi : Function.Bijective insert)
    (g : Fin (n+1) × Equiv.Perm (Fin n) → ℤ)
    (hg : ∀ x, (if hasDisjointLongest (insert x) then (1 : ℤ) else 0) -
               (if hasDisjointLongest x.2 then (1 : ℤ) else 0) = g x) :
    proportion (n+1) - proportion n = (∑ x, (g x : ℝ)) / ((n+1).factorial : ℝ) := by
  classical
  let f (m : ℕ) (σ : Equiv.Perm (Fin m)) : ℝ := if hasDisjointLongest σ then 1 else 0
  have he (x) : (g x : ℝ) = f (n+1) (insert x) - f n x.2 := by
    rw [← hg]
    by_cases h : hasDisjointLongest (insert x) <;> by_cases j : hasDisjointLongest x.2 <;> simp [f,h,j]
  have prop (m : ℕ) : proportion m = (∑ σ, f m σ) / (m.factorial : ℝ) := by
    simp [proportion, f]
  rw [prop,prop]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, hi.sum_comp (f (n+1))]
  have dup : (∑ x : Fin (n+1) × Equiv.Perm (Fin n), f n x.2) =
      (n+1 : ℝ) * ∑ σ, f n σ := by
    rw [Fintype.sum_prod_type]
    simp
  rw [dup,Nat.factorial_succ]
  push_cast
  have pos : (0 : ℝ) < n.factorial := by positivity
  field_simp

/-- Eventually more insertions increase the union rank than increase the two
individual ranks counted with multiplicity. -/
def H1 : Prop :=
  let F (k m : ℕ) (π : Equiv.Perm (Fin m)) := Finset.univ.filter fun s : Finset (Fin m) =>
    ∃ a b : Finset (Fin m), StrictMonoOn π (a : Set _) ∧ StrictAntiOn π (b : Set _) ∧
      s = (if k = 0 then a else if k = 1 then b else a ∪ b)
  let ins (n : ℕ) (x : Fin (n+1) × Equiv.Perm (Fin n)) :=
    (finSuccEquiv' (Fin.last n)).trans ((Equiv.optionCongr x.2).trans (finSuccEquiv' x.1).symm)
  let gain (n : ℕ) (x : Fin (n+1) × Equiv.Perm (Fin n)) (k : ℕ) : ℤ :=
    if (F k n x.2).sup Finset.card < (F k (n+1) (ins n x)).sup Finset.card then 1 else 0
  let flux (n : ℕ) : ℝ :=
    (∑ x : Fin (n+1) × Equiv.Perm (Fin n), ((gain n x 2 - gain n x 0 - gain n x 1 : ℤ) : ℝ)) /
      ((n+1).factorial : ℝ)
  ∀ᶠ n in atTop, 0 < flux n

/-- Cumulative signed insertion frequencies tend to minus one half. -/
def H2 : Prop :=
  let F (k m : ℕ) (π : Equiv.Perm (Fin m)) := Finset.univ.filter fun s : Finset (Fin m) =>
    ∃ a b : Finset (Fin m), StrictMonoOn π (a : Set _) ∧ StrictAntiOn π (b : Set _) ∧
      s = (if k = 0 then a else if k = 1 then b else a ∪ b)
  let ins (n : ℕ) (x : Fin (n+1) × Equiv.Perm (Fin n)) :=
    (finSuccEquiv' (Fin.last n)).trans ((Equiv.optionCongr x.2).trans (finSuccEquiv' x.1).symm)
  let gain (n : ℕ) (x : Fin (n+1) × Equiv.Perm (Fin n)) (k : ℕ) : ℤ :=
    if (F k n x.2).sup Finset.card < (F k (n+1) (ins n x)).sup Finset.card then 1 else 0
  let flux (n : ℕ) : ℝ :=
    (∑ x : Fin (n+1) × Equiv.Perm (Fin n), ((gain n x 2 - gain n x 0 - gain n x 1 : ℤ) : ℝ)) /
      ((n+1).factorial : ℝ)
  Tendsto (fun N => ∑ n ∈ Finset.range N, flux n) atTop (𝓝 (-(1/2 : ℝ)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_480604.main := by
  classical
  intro growth mass
  let F (k m : ℕ) (π : Equiv.Perm (Fin m)) := Finset.univ.filter fun s : Finset (Fin m) =>
    ∃ a b : Finset (Fin m), StrictMonoOn π (a : Set _) ∧ StrictAntiOn π (b : Set _) ∧
      s = (if k = 0 then a else if k = 1 then b else a ∪ b)
  let ins (n : ℕ) (x : Fin (n+1) × Equiv.Perm (Fin n)) :=
    (finSuccEquiv' (Fin.last n)).trans ((Equiv.optionCongr x.2).trans (finSuccEquiv' x.1).symm)
  let gain (n : ℕ) (x : Fin (n+1) × Equiv.Perm (Fin n)) (k : ℕ) : ℤ :=
    if (F k n x.2).sup Finset.card < (F k (n+1) (ins n x)).sup Finset.card then 1 else 0
  let flux (n : ℕ) : ℝ :=
    (∑ x : Fin (n+1) × Equiv.Perm (Fin n), ((gain n x 2 - gain n x 0 - gain n x 1 : ℤ) : ℝ)) /
      ((n+1).factorial : ℝ)
  change ∀ᶠ n in atTop, 0 < flux n at growth
  change Tendsto (fun N => ∑ n ∈ Finset.range N, flux n) atTop (𝓝 (-(1/2 : ℝ))) at mass
  have recurrence (n : ℕ) : proportion (n+1) - proportion n = flux n := by
    apply average_step (ins n) (insert_bijective n)
    intro x
    refine signed_step x.1 x.2 (ins n x) ?_ F ?_
    · intro i
      simp [ins,finSuccEquiv'_last_apply_castSucc]
    · intro k m π s
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
  have base : proportion 0 = 1 := by
    have h (σ : Equiv.Perm (Fin 0)) : hasDisjointLongest σ := by
      refine ⟨∅,∅,by simp,by intro x; exact x.elim0,by intro x; exact x.elim0,?_,?_⟩ <;> intro s _ <;> rw [Subsingleton.elim s (∅ : Finset (Fin 0))]
    simp [proportion,h,Fintype.card_perm]
  have accum (N : ℕ) : ∑ n ∈ Finset.range N, flux n = proportion N - 1 := by
    induction N with
    | zero => simp [base]
    | succ N ih => rw [Finset.sum_range_succ,ih,← recurrence]; ring
  constructor
  · filter_upwards [growth] with n hn
    linarith [recurrence n]
  · have hh : Tendsto (fun N => (∑ n ∈ Finset.range N, flux n) + 1) atTop
        (𝓝 (-(1/2 : ℝ) + 1)) := mass.add_const 1
    simpa only [accum,sub_add_cancel,show -(1/2:ℝ)+1 = 1/2 by norm_num] using hh

end OMA.R_mo_480604_R1
