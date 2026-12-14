import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H1_R1

/-!
# Proof of the Černý subset-height bound for n ≤ 4

We prove `OMA.R_CernyConjecture_cerny_conjecture_R3_H1_R1.H1`: every subset
height function `h : Finset (Fin n) → ℕ` with `n ≤ 4` satisfies
`h Finset.univ ≤ (n - 1)^2`.

- For `n ≤ 1`, `univ.card ≤ 1` so `h univ = 0`.
- For `n = 2`, one step from `univ` reaches size `≤ 1`, so `h univ ≤ 1`.
- For `n = 3`, one step from `univ` reaches size `≤ 2`, where every pair has
  height at most `3.choose 2 = 3`, giving `h univ ≤ 4`.
- For `n = 4`, if `h univ ≥ 10`, every admissible map has rank at least 3 and
  there is a unique pair of height 1. Relabeling `Fin 4` normalizes this pair
  to `{0, 1}` and fixes the triple heights `h {1,2,3} = 9`, `h {0,2,3} = 8`,
  `h {0,1,2} = 7`, `h {0,1,3} ≤ 6`, forcing `h` to be a bijection from pairs
  onto `{1, 2, 3, 4, 5, 6}` and restricting all admissible maps to 6 rank-3
  maps and 8 bijections. A finite check over the 120 permutations of
  `[2, 3, 4, 5, 6]` rules out all remaining configurations.
-/

namespace CernySmallN4

open OMA.R_CernyConjecture_cerny_conjecture_R3_H1_R1

private theorem fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  fin_cases a <;> simp

private theorem triple_cases (T : Finset (Fin 4)) (hT : T.card = 3) :
    T = {1, 2, 3} ∨ T = {0, 2, 3} ∨ T = {0, 1, 3} ∨ T = {0, 1, 2} := by
  classical
  have hcomp : ((Finset.univ : Finset (Fin 4)) \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hT]
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcomp
  have heq : T = Finset.univ.erase m := by
    ext z
    constructor
    · intro hz
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ z⟩
      intro rfl
      have : z ∈ Finset.univ \ T := by rw [hm]; simp
      exact (Finset.mem_sdiff.mp this).2 hz
    · intro hz
      by_contra hnot
      have : z ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩
      rw [hm, Finset.mem_singleton] at this
      exact (Finset.mem_erase.mp hz).1 this
  rw [heq]
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · left; decide
  · right; left; decide
  · right; right; left; decide
  · right; right; right; decide

/-- If two distinct pairs both have height 1, every pair has height at most
`n.choose 2 - 1`. -/
private theorem pair_height_le_sub_one {n : ℕ} (h : Finset (Fin n) → ℕ)
    (zero : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (down : ∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S)
    {P₁ P₂ : Finset (Fin n)} (hne : P₁ ≠ P₂)
    (hP₁c : P₁.card = 2) (hP₂c : P₂.card = 2)
    (hP₁ : h P₁ = 1) (hP₂ : h P₂ = 1)
    (S : Finset (Fin n)) (hS : S.card ≤ 2) : h S ≤ n.choose 2 - 1 := by
  classical
  by_cases h1 : S.card ≤ 1
  · rw [(zero S).2 h1]
    exact Nat.zero_le _
  have h2 : S.card = 2 := by omega
  have level : ∀ (U : Finset (Fin n)), U.card = 2 → ∀ k, 1 ≤ k → k ≤ h U →
      ∃ P : Finset (Fin n), P.card = 2 ∧ h P = k := by
    intro U hU k hk1 hkU
    induction hd : h U using Nat.strong_induction_on generalizing U with
    | h d ih =>
      by_cases hsame : k = h U
      · exact ⟨U, hU, hsame.symm⟩
      obtain ⟨f, hf, hlt⟩ := down U (by omega)
      have hstep := hf U
      have hpos : 1 ≤ h (U.image f) := by omega
      have hgt1 : 1 < (U.image f).card := by
        by_contra! hle1
        have := (zero (U.image f)).2 hle1
        omega
      have hle2 : (U.image f).card ≤ 2 := Finset.card_image_le.trans hU.le
      exact ih _ (hd ▸ hlt) (U.image f) (by omega) (by omega) rfl
  have hsub : Finset.Icc 1 (h S) ⊆ ((Finset.univ.powersetCard 2).erase P₂).image h := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hk1 : k = 1
    · subst hk1
      refine Finset.mem_image.mpr ⟨P₁, Finset.mem_erase.mpr ⟨hne, ?_⟩, hP₁⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ P₁, hP₁c⟩
    · obtain ⟨P, hPc, hPk⟩ := level S h2 k hk.1 hk.2
      have hPne : P ≠ P₂ := by
        intro heq
        rw [heq, hP₂] at hPk
        exact hk1 hPk.symm
      refine Finset.mem_image.mpr ⟨P, Finset.mem_erase.mpr ⟨hPne, ?_⟩, hPk⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ P, hPc⟩
  have hP₂mem : P₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ P₂, hP₂c⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Nat.card_Icc, Finset.card_erase_of_mem hP₂mem, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin] at hcard
  omega

private def hTransport {n : ℕ} (e : Fin n ≃ Fin n) (h : Finset (Fin n) → ℕ)
    (S : Finset (Fin n)) : ℕ :=
  h (S.image e)

/-- Transporting a height function along a permutation of `Fin n` preserves all
axioms and `h Finset.univ`. -/
private theorem transport_equiv {n : ℕ} (e : Fin n ≃ Fin n)
    (h : Finset (Fin n) → ℕ)
    (zero : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (mono : Monotone h)
    (down : ∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) :
    (∀ S, hTransport e h S = 0 ↔ S.card ≤ 1) ∧ Monotone (hTransport e h) ∧
    (∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, hTransport e h T ≤ hTransport e h (T.image f) + 1) ∧
      hTransport e h (S.image f) < hTransport e h S) ∧
    hTransport e h Finset.univ = h Finset.univ := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S
    unfold hTransport
    rw [zero (S.image e), Finset.card_image_of_injective S e.injective]
  · intro S T hST
    exact mono (Finset.image_subset_image hST)
  · intro S hS
    have hSe : 1 < (S.image e).card := by
      rwa [Finset.card_image_of_injective S e.injective]
    obtain ⟨f, hf, hlt⟩ := down (S.image e) hSe
    refine ⟨fun x => e.symm (f (e x)), ?_, ?_⟩
    · intro T
      unfold hTransport
      have himg : (T.image (fun x => e.symm (f (e x)))).image e = (T.image e).image f := by
        simp [Finset.image_image, Function.comp_def]
      rw [himg]
      exact hf (T.image e)
    · unfold hTransport
      have himg : (S.image (fun x => e.symm (f (e x)))).image e = (S.image e).image f := by
        simp [Finset.image_image, Function.comp_def]
      rw [himg]
      exact hlt
  · unfold hTransport
    have huniv : (Finset.univ : Finset (Fin n)).image e = Finset.univ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨e.symm y, e.apply_symm_apply y⟩
    rw [huniv]

/- ### Decidable finite check for the normalized `n = 4`, `h univ = 10` case -/

private def apply4 (f : Nat × Nat × Nat × Nat) (x : Nat) : Nat :=
  match x with
  | 0 => f.1
  | 1 => f.2.1
  | 2 => f.2.2.1
  | _ => f.2.2.2

private def pairVal (v : Nat × Nat × Nat × Nat × Nat) (a b : Nat) : Nat :=
  let lo := min a b
  let hi := max a b
  if lo == 0 && hi == 1 then 1
  else if lo == 0 && hi == 2 then v.1
  else if lo == 0 && hi == 3 then v.2.1
  else if lo == 1 && hi == 2 then v.2.2.1
  else if lo == 1 && hi == 3 then v.2.2.2.1
  else if lo == 2 && hi == 3 then v.2.2.2.2
  else 0

private def otherPairs : List (Nat × Nat) :=
  [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def allPairs : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def rank3List : List (Nat × Nat × Nat × Nat) :=
  [(1, 1, 2, 3), (1, 1, 3, 2), (2, 2, 1, 3),
   (2, 2, 3, 1), (3, 3, 1, 2), (3, 3, 2, 1)]

private def bijList : List (Nat × Nat × Nat × Nat) :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 3, 1, 2), (0, 3, 2, 1),
   (1, 0, 2, 3), (1, 0, 3, 2), (1, 3, 0, 2), (1, 3, 2, 0)]

private def rank3Ok (v : Nat × Nat × Nat × Nat × Nat) (f : Nat × Nat × Nat × Nat) : Bool :=
  otherPairs.all (fun p => pairVal v p.1 p.2 ≤ pairVal v (apply4 f p.1) (apply4 f p.2) + 1) &&
  (pairVal v (apply4 f 1) (apply4 f 2) == 6)

private def bijOk (v : Nat × Nat × Nat × Nat × Nat) (allowG3Eq2 : Bool)
    (g : Nat × Nat × Nat × Nat) : Bool :=
  allPairs.all (fun p => pairVal v p.1 p.2 ≤ pairVal v (apply4 g p.1) (apply4 g p.2) + 1) &&
  (decide (apply4 g 3 ≠ 2) || allowG3Eq2)

private def configPossible (v : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let R := rank3List.filter (rank3Ok v)
  R.any fun d =>
    let allowG3Eq2 := decide (5 ≤ pairVal v (apply4 d 1) (apply4 d 3))
    let B := bijList.filter (bijOk v allowG3Eq2)
    B.any (fun g => apply4 g 0 == 1) &&
    B.any (fun g => apply4 g 1 == 3) &&
    otherPairs.all (fun p =>
      (R ++ B).any (fun f => pairVal v (apply4 f p.1) (apply4 f p.2) < pairVal v p.1 p.2))

private def insertAll (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (fun zs => y :: zs)

private def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertAll x)

private def allConfigs : List (Nat × Nat × Nat × Nat × Nat) :=
  (perms [2, 3, 4, 5, 6]).filterMap fun l =>
    match l with
    | [a, b, c, d, e] => some (a, b, c, d, e)
    | _ => none

private theorem no_valid_n4_config : allConfigs.all (fun v => !configPossible v) = true := by
  decide

private theorem mem_insertAll_of_perm {x : Nat} {l l' : List Nat}
    (h : l'.Perm (x :: l)) : ∃ m, m.Perm l ∧ l' ∈ insertAll x m := by
  have hx : x ∈ l' := h.symm.subset (List.mem_cons_self ..)
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  have hst : (s ++ t).Perm l := by
    have h1 : (s ++ x :: t).Perm (x :: (s ++ t)) := List.perm_middle
    exact (h1.symm.trans h).cons_inv
  refine ⟨s ++ t, hst, ?_⟩
  clear h hx hst
  induction s with
  | nil => cases t <;> simp [insertAll]
  | cons y s ih =>
    simp only [List.cons_append, insertAll, List.mem_cons, List.mem_map]
    right
    exact ⟨s ++ x :: t, ih, rfl⟩

private theorem mem_perms_of_perm {l base : List Nat} (h : l.Perm base) : l ∈ perms base := by
  induction base generalizing l with
  | nil =>
    rw [List.perm_nil.mp h]
    simp [perms]
  | cons x xs ih =>
    obtain ⟨m, hm, hmem⟩ := mem_insertAll_of_perm h
    simp only [perms, List.mem_flatMap]
    exact ⟨m, ih hm, hmem⟩

private theorem mem_allConfigs_of_perm {a b c d e : Nat}
    (hp : [a, b, c, d, e].Perm [2, 3, 4, 5, 6]) :
    (a, b, c, d, e) ∈ allConfigs := by
  simp only [allConfigs, List.mem_filterMap]
  exact ⟨[a, b, c, d, e], mem_perms_of_perm hp, rfl⟩

private def enc4 (f : Fin 4 → Fin 4) : Nat × Nat × Nat × Nat :=
  ((f 0).val, (f 1).val, (f 2).val, (f 3).val)

private theorem apply4_enc4 (f : Fin 4 → Fin 4) (x : Fin 4) :
    apply4 (enc4 f) x.val = (f x).val := by
  fin_cases x <;> rfl

private theorem enc4_mem_rank3List (f : Fin 4 → Fin 4)
    (h01 : f 0 = f 1)
    (himg : Finset.univ.image f = ({1, 2, 3} : Finset (Fin 4))) :
    enc4 f ∈ rank3List := by
  have h1 : f 1 ∈ ({1, 2, 3} : Finset (Fin 4)) := himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ 1)
  have h2 : f 2 ∈ ({1, 2, 3} : Finset (Fin 4)) := himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ 2)
  have h3 : f 3 ∈ ({1, 2, 3} : Finset (Fin 4)) := himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ 3)
  have hne12 : f 1 ≠ f 2 := by
    intro heq
    have hsub : Finset.univ.image f ⊆ {f 1, f 3} := by
      intro y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      fin_cases x <;> simp [h01, heq]
    have hc := Finset.card_le_card hsub
    rw [himg] at hc
    have hc1 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
    have hc2 : ({f 1, f 3} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
    omega
  have hne13 : f 1 ≠ f 3 := by
    intro heq
    have hsub : Finset.univ.image f ⊆ {f 1, f 2} := by
      intro y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      fin_cases x <;> simp [h01, heq]
    have hc := Finset.card_le_card hsub
    rw [himg] at hc
    have hc1 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
    have hc2 : ({f 1, f 2} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
    omega
  have hne23 : f 2 ≠ f 3 := by
    intro heq
    have hsub : Finset.univ.image f ⊆ {f 1, f 2} := by
      intro y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      fin_cases x <;> simp [h01, heq]
    have hc := Finset.card_le_card hsub
    rw [himg] at hc
    have hc1 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
    have hc2 : ({f 1, f 2} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
  unfold enc4 rank3List
  rw [h01]
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
    simp_all

private theorem enc4_mem_bijList (g : Fin 4 → Fin 4)
    (hinj : Function.Injective g)
    (hg0 : g 0 = 0 ∨ g 0 = 1) (hg1 : g 1 ≠ 2) :
    enc4 g ∈ bijList := by
  have hne01 : g 0 ≠ g 1 := fun h => by have := hinj h; contradiction
  have hne02 : g 0 ≠ g 2 := fun h => by have := hinj h; contradiction
  have hne03 : g 0 ≠ g 3 := fun h => by have := hinj h; contradiction
  have hne12 : g 1 ≠ g 2 := fun h => by have := hinj h; contradiction
  have hne13 : g 1 ≠ g 3 := fun h => by have := hinj h; contradiction
  have hne23 : g 2 ≠ g 3 := fun h => by have := hinj h; contradiction
  unfold enc4 bijList
  rcases hg0 with h0 | h0 <;> rcases fin4_cases (g 1) with h1 | h1 | h1 | h1 <;>
    rcases fin4_cases (g 2) with h2 | h2 | h2 | h2 <;> rcases fin4_cases (g 3) with h3 | h3 | h3 | h3 <;>
    simp_all

private theorem pairVal_eq_h (h : Finset (Fin 4) → ℕ) (h01 : h {0, 1} = 1)
    (x y : Fin 4) (hxy : x ≠ y) :
    pairVal (h {0, 2}, h {0, 3}, h {1, 2}, h {1, 3}, h {2, 3}) x.val y.val = h {x, y} := by
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases y with rfl | rfl | rfl | rfl <;>
    first
    | exact (hxy rfl).elim
    | (simp [pairVal, h01]; try rw [Finset.pair_comm]; try simp [h01])

/-- Normalized `n = 4` contradiction: no height function can have
`h {0,1} = 1`, `h {1,2,3} = 9`, `h {0,2,3} = 8`, `h {0,1,2} = 7`, `h univ = 10`
with `{0, 1}` the unique pair of height 1 and all admissible maps of rank ≥ 3. -/
private theorem n4_normalized_false (h : Finset (Fin 4) → ℕ)
    (zero : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (down : ∀ S, 1 < S.card → ∃ f : Fin 4 → Fin 4,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S)
    (hpair_le : ∀ S, S.card ≤ 2 → h S ≤ 6)
    (hrank3 : ∀ f : Fin 4 → Fin 4, (∀ T, h T ≤ h (T.image f) + 1) →
      3 ≤ (Finset.univ.image f).card)
    (huniq1 : ∀ P : Finset (Fin 4), P.card = 2 → h P = 1 → P = {0, 1})
    (h01 : h {0, 1} = 1)
    (hT3 : h {1, 2, 3} = 9)
    (hT2 : h {0, 2, 3} = 8)
    (hT1 : h {0, 1, 2} = 7)
    (huniv : h Finset.univ = 10) : False := by
  classical
  have noninj_props : ∀ f : Fin 4 → Fin 4, (∀ T, h T ≤ h (T.image f) + 1) →
      ¬ Function.Injective f →
      f 0 = f 1 ∧ Finset.univ.image f = ({1, 2, 3} : Finset (Fin 4)) ∧
      h {f 1, f 2} = 6 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3 ∧ f 2 ≠ f 3 := by
    intro f hf hni
    have hnotinj : ∃ x y : Fin 4, x ≠ y ∧ f x = f y := by
      by_contra! hall
      exact hni fun x y hxy => by_contra fun hne => hall x y hne hxy
    obtain ⟨x, y, hxy, hfxy⟩ := hnotinj
    have hPcard : ({x, y} : Finset (Fin 4)).card = 2 := Finset.card_pair hxy
    have hPimg : (({x, y} : Finset (Fin 4)).image f).card ≤ 1 := by simp [hfxy]
    have hPle1 : h {x, y} ≤ 1 := by
      have := hf {x, y}; rw [(zero _).2 hPimg] at this; omega
    have hPpos : 1 ≤ h {x, y} := by
      by_contra! h0; have := (zero {x, y}).1 (by omega); omega
    have hPeq : ({x, y} : Finset (Fin 4)) = {0, 1} := huniq1 {x, y} hPcard (by omega)
    have hf01 : f 0 = f 1 := by
      have h0mem : (0 : Fin 4) ∈ ({x, y} : Finset (Fin 4)) := by rw [hPeq]; simp
      have h1mem : (1 : Fin 4) ∈ ({x, y} : Finset (Fin 4)) := by rw [hPeq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem h1mem
      rcases h0mem with h0 | h0 <;> rcases h1mem with h1 | h1
      · exact absurd (h0.trans h1.symm) (by decide)
      · rw [h0, h1, hfxy]
      · rw [h0, h1, hfxy.symm]
      · exact absurd (h0.trans h1.symm) (by decide)
    have hrcard : (Finset.univ.image f).card = 3 := by
      have hge := hrank3 f hf
      have hlt : (Finset.univ.image f).card < 4 := by
        by_contra! h4
        have heq : (Finset.univ.image f).card = (Finset.univ : Finset (Fin 4)).card := by
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := f)
          simp at this ⊢; omega
        have hinjOn := Finset.injOn_of_card_image_eq heq
        exact hni fun a b hab => hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
      omega
    have himg9 : 9 ≤ h (Finset.univ.image f) := by
      have := hf Finset.univ; omega
    have hT0_img : ({0, 1, 3} : Finset (Fin 4)).image f = {f 1, f 3} := by
      ext z; simp [hf01]
    have hT0_le7 : h {0, 1, 3} ≤ 7 := by
      have := hf {0, 1, 3}; rw [hT0_img] at this
      have hp := hpair_le {f 1, f 3} Finset.card_le_two; omega
    have himg_eq : Finset.univ.image f = ({1, 2, 3} : Finset (Fin 4)) := by
      rcases triple_cases (Finset.univ.image f) hrcard with h1 | h2 | h3 | h4
      · exact h1
      · rw [h2] at himg9; omega
      · rw [h3] at himg9; omega
      · rw [h4] at himg9; omega
    have hT1_img : ({0, 1, 2} : Finset (Fin 4)).image f = {f 1, f 2} := by
      ext z; simp [hf01]
    have h12_eq6 : h {f 1, f 2} = 6 := by
      have := hf {0, 1, 2}; rw [hT1_img, hT1] at this
      have hp := hpair_le {f 1, f 2} Finset.card_le_two; omega
    have hf12 : f 1 ≠ f 2 := by
      intro heq
      have hcard1 : ({f 1, f 2} : Finset (Fin 4)).card ≤ 1 := by simp [heq]
      have := (zero {f 1, f 2}).2 hcard1; omega
    have hf13 : f 1 ≠ f 3 := by
      intro heq
      have hsub : Finset.univ.image f ⊆ {f 1, f 2} := by
        intro y hy; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
        fin_cases z <;> simp [hf01, heq]
      have hc := Finset.card_le_card hsub; rw [hrcard] at hc
      have := Finset.card_le_two (a := f 1) (b := f 2); omega
    have hf23 : f 2 ≠ f 3 := by
      intro heq
      have hsub : Finset.univ.image f ⊆ {f 1, f 2} := by
        intro y hy; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
        fin_cases z <;> simp [hf01, heq]
      have hc := Finset.card_le_card hsub; rw [hrcard] at hc
      have := Finset.card_le_two (a := f 1) (b := f 2); omega
    exact ⟨hf01, himg_eq, h12_eq6, hf12, hf13, hf23⟩
  obtain ⟨d, hd_adm, hd_lt⟩ := down Finset.univ (by decide)
  have hd_ni : ¬ Function.Injective d := by
    intro hinj
    have hsurj : Function.Surjective d := Finite.injective_iff_surjective.mp hinj
    have himg : Finset.univ.image d = Finset.univ := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact hsurj y
    rw [himg] at hd_lt; omega
  obtain ⟨hd01, hd_img, hd12_6, hd12_ne, hd13_ne, hd23_ne⟩ := noninj_props d hd_adm hd_ni
  have level : ∀ (U : Finset (Fin 4)), U.card = 2 → ∀ k, 1 ≤ k → k ≤ h U →
      ∃ P : Finset (Fin 4), P.card = 2 ∧ h P = k := by
    intro U hU k hk1 hkU
    induction hd' : h U using Nat.strong_induction_on generalizing U with
    | h m ih =>
      by_cases hsame : k = h U
      · exact ⟨U, hU, hsame.symm⟩
      obtain ⟨f, hf, hlt⟩ := down U (by omega)
      have hstep := hf U
      have hpos : 1 ≤ h (U.image f) := by omega
      have hgt1 : 1 < (U.image f).card := by
        by_contra! hle1; have := (zero (U.image f)).2 hle1; omega
      have hle2 : (U.image f).card ≤ 2 := Finset.card_image_le.trans hU.le
      exact ih _ (hd' ▸ hlt) (U.image f) (by omega) (by omega) rfl
  have himg_pairs : (Finset.univ.powersetCard 2 : Finset (Finset (Fin 4))).image h =
      Finset.Icc 1 6 := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hk
      have hPc := (Finset.mem_powersetCard.mp hP).2
      have hpos : 1 ≤ h P := by
        by_contra! h0; have := (zero P).1 (by omega); omega
      exact Finset.mem_Icc.mpr ⟨hpos, hpair_le P (by omega)⟩
    · have hsub : Finset.Icc 1 6 ⊆ (Finset.univ.powersetCard 2 : Finset (Finset (Fin 4))).image h := by
        intro k hk; rw [Finset.mem_Icc] at hk
        obtain ⟨P, hPc, hPk⟩ := level {d 1, d 2} (Finset.card_pair hd12_ne) k hk.1 (by omega)
        exact Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ P, hPc⟩, hPk⟩
      exact Finset.card_le_card hsub
  have hinj_pairs : Set.InjOn h ↑(Finset.univ.powersetCard 2 : Finset (Finset (Fin 4))) := by
    apply Finset.injOn_of_card_image_eq
    rw [himg_pairs]
    decide
  have hd13_ne_pair : ({d 1, d 3} : Finset (Fin 4)) ≠ {d 1, d 2} := by
    intro heq
    have hmem : d 3 ∈ ({d 1, d 2} : Finset (Fin 4)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact hd13_ne h1.symm
    · exact hd23_ne h2.symm
  have hd13_le5 : h {d 1, d 3} ≤ 5 := by
    have h6 := hpair_le {d 1, d 3} Finset.card_le_two
    have hne6 : h {d 1, d 3} ≠ 6 := by
      intro heq
      have := hinj_pairs
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hd13_ne⟩)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hd12_ne⟩)
        (heq.trans hd12_6.symm)
      exact hd13_ne_pair this
    omega
  have hT0_le_d13 : h {0, 1, 3} ≤ h {d 1, d 3} + 1 := by
    have hT0_img : ({0, 1, 3} : Finset (Fin 4)).image d = {d 1, d 3} := by
      ext z; simp [hd01]
    have := hd_adm {0, 1, 3}
    rwa [hT0_img] at this
  have hT0_le6 : h {0, 1, 3} ≤ 6 := by omega
  let v : Nat × Nat × Nat × Nat × Nat := (h {0, 2}, h {0, 3}, h {1, 2}, h {1, 3}, h {2, 3})
  have hv_perm : [h {0, 2}, h {0, 3}, h {1, 2}, h {1, 3}, h {2, 3}].Perm [2, 3, 4, 5, 6] := by
    have hnodup : ([h {0, 1}, h {0, 2}, h {0, 3}, h {1, 2}, h {1, 3}, h {2, 3}] : List ℕ).Nodup := by
      have hlist : ([{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}] : List (Finset (Fin 4))).Nodup := by
        decide
      have hmem : ∀ P ∈ ([{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}] : List (Finset (Fin 4))),
          P ∈ (Finset.univ.powersetCard 2 : Finset (Finset (Fin 4))) := by
        decide
      have : (([{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}] : List (Finset (Fin 4))).map h).Nodup := by
        rw [List.nodup_map_iff_inj_on hlist]
        intro a ha b hb hab
        exact hinj_pairs (hmem a ha) (hmem b hb) hab
      simpa using this
    have hnodup5 : ([h {0, 2}, h {0, 3}, h {1, 2}, h {1, 3}, h {2, 3}] : List ℕ).Nodup :=
      (List.nodup_cons.mp hnodup).2
    have hpos_pair : ∀ P : Finset (Fin 4), P.card = 2 → 1 ≤ h P := by
      intro P hPc
      by_contra! h0
      have := (zero P).1 (by omega)
      omega
    have hsub5 : ∀ x ∈ ([h {0, 2}, h {0, 3}, h {1, 2}, h {1, 3}, h {2, 3}] : List ℕ),
        x ∈ ([2, 3, 4, 5, 6] : List ℕ) := by
      have hne1 : ∀ x ∈ ([h {0, 2}, h {0, 3}, h {1, 2}, h {1, 3}, h {2, 3}] : List ℕ), x ≠ 1 := by
        intro x hx heq
        have hnot := (List.nodup_cons.mp hnodup).1
        rw [h01] at hnot
        exact hnot (heq ▸ hx)
      intro x hx
      have h1 : x ≠ 1 := hne1 x hx
      have hbounds : 1 ≤ x ∧ x ≤ 6 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hpos_pair _ (by decide), hpair_le _ (by decide)⟩
        · exact ⟨hpos_pair _ (by decide), hpair_le _ (by decide)⟩
        · exact ⟨hpos_pair _ (by decide), hpair_le _ (by decide)⟩
        · exact ⟨hpos_pair _ (by decide), hpair_le _ (by decide)⟩
        · exact ⟨hpos_pair _ (by decide), hpair_le _ (by decide)⟩
      have : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
    have hnodup_tgt : ([2, 3, 4, 5, 6] : List ℕ).Nodup := by decide
    have hfs_eq : ([h {0, 2}, h {0, 3}, h {1, 2}, h {1, 3}, h {2, 3}] : List ℕ).toFinset =
        ([2, 3, 4, 5, 6] : List ℕ).toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; exact List.mem_toFinset.mpr (hsub5 x (List.mem_toFinset.mp hx))
      · rw [List.toFinset_card_of_nodup hnodup5, List.toFinset_card_of_nodup hnodup_tgt]; rfl
    exact List.perm_iff_count.mpr fun a => by
      by_cases ha : a ∈ ([2, 3, 4, 5, 6] : List ℕ)
      · have ha' : a ∈ ([h {0, 2}, h {0, 3}, h {1, 2}, h {1, 3}, h {2, 3}] : List ℕ) := by
          rw [← List.mem_toFinset, hfs_eq, List.mem_toFinset]; exact ha
        rw [List.count_eq_one_of_mem hnodup5 ha', List.count_eq_one_of_mem hnodup_tgt ha]
      · have ha' : a ∉ ([h {0, 2}, h {0, 3}, h {1, 2}, h {1, 3}, h {2, 3}] : List ℕ) := by
          intro hm; exact ha (hsub5 a hm)
        rw [List.count_eq_zero.mpr ha', List.count_eq_zero.mpr ha]
  have pair_step_ok : ∀ (f : Fin 4 → Fin 4) (x y : Fin 4),
      (∀ T, h T ≤ h (T.image f) + 1) → x ≠ y → f x ≠ f y →
      pairVal v x.val y.val ≤ pairVal v (apply4 (enc4 f) x.val) (apply4 (enc4 f) y.val) + 1 := by
    intro f x y hf hxy hfxy
    dsimp only [v]
    rw [pairVal_eq_h h h01 x y hxy, apply4_enc4 f x, apply4_enc4 f y,
      pairVal_eq_h h h01 (f x) (f y) hfxy]
    simpa [Finset.image_insert] using hf {x, y}
  have h_rank3_mem : ∀ f : Fin 4 → Fin 4, (∀ T, h T ≤ h (T.image f) + 1) →
      ¬ Function.Injective f → enc4 f ∈ rank3List.filter (rank3Ok v) := by
    intro f hf hni
    obtain ⟨hf01, hfimg, hf12_6, hf12, hf13, hf23⟩ := noninj_props f hf hni
    rw [List.mem_filter]
    refine ⟨enc4_mem_rank3List f hf01 hfimg, ?_⟩
    unfold rank3Ok
    rw [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [decide_eq_true_eq]
      have hcases : p = (0, 2) ∨ p = (0, 3) ∨ p = (1, 2) ∨ p = (1, 3) ∨ p = (2, 3) := by
        simpa [otherPairs] using hp
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact pair_step_ok f 0 2 hf (by decide) (hf01 ▸ hf12)
      · exact pair_step_ok f 0 3 hf (by decide) (hf01 ▸ hf13)
      · exact pair_step_ok f 1 2 hf (by decide) hf12
      · exact pair_step_ok f 1 3 hf (by decide) hf13
      · exact pair_step_ok f 2 3 hf (by decide) hf23
    · change pairVal (h {0, 2}, h {0, 3}, h {1, 2}, h {1, 3}, h {2, 3})
        (apply4 (enc4 f) (1 : Fin 4).val) (apply4 (enc4 f) (2 : Fin 4).val) = 6
      rw [apply4_enc4 f 1, apply4_enc4 f 2, pairVal_eq_h h h01 (f 1) (f 2) hf12]
      exact hf12_6
  have erase_img : ∀ (g : Fin 4 → Fin 4), Function.Injective g → ∀ a : Fin 4,
      (Finset.univ.erase a).image g = Finset.univ.erase (g a) := by
    intro g hinj a
    have hsurj : Function.Surjective g := Finite.injective_iff_surjective.mp hinj
    ext y
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨x, hxa, rfl⟩; exact fun h => hxa (hinj h)
    · intro hne; obtain ⟨x, rfl⟩ := hsurj y; exact ⟨x, fun h => hne (congrArg g h), rfl⟩
  let allowG3Eq2 := decide (5 ≤ pairVal v (apply4 (enc4 d) 1) (apply4 (enc4 d) 3))
  have h_bij_mem : ∀ g : Fin 4 → Fin 4, (∀ T, h T ≤ h (T.image g) + 1) →
      Function.Injective g → enc4 g ∈ bijList.filter (bijOk v allowG3Eq2) := by
    intro g hg hinj
    have hg0 : g 0 = 0 ∨ g 0 = 1 := by
      have h9 := hg {1, 2, 3}
      have he : ({1, 2, 3} : Finset (Fin 4)) = Finset.univ.erase 0 := by decide
      rw [he, erase_img g hinj 0] at h9
      rcases fin4_cases (g 0) with h0 | h1 | h2 | h3
      · left; exact h0
      · right; exact h1
      · rw [h2, show (Finset.univ.erase 2 : Finset (Fin 4)) = {0, 1, 3} by decide] at h9
        rw [← he, hT3] at h9; omega
      · rw [h3, show (Finset.univ.erase 3 : Finset (Fin 4)) = {0, 1, 2} by decide] at h9
        rw [← he, hT3] at h9; omega
    have hg1 : g 1 ≠ 2 := by
      intro h2
      have h8 := hg {0, 2, 3}
      have he : ({0, 2, 3} : Finset (Fin 4)) = Finset.univ.erase 1 := by decide
      rw [he, erase_img g hinj 1, h2,
        show (Finset.univ.erase 2 : Finset (Fin 4)) = {0, 1, 3} by decide] at h8
      rw [← he, hT2] at h8; omega
    rw [List.mem_filter]
    refine ⟨enc4_mem_bijList g hinj hg0 hg1, ?_⟩
    unfold bijOk
    rw [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [decide_eq_true_eq]
      have hcases : p = (0, 1) ∨ p = (0, 2) ∨ p = (0, 3) ∨ p = (1, 2) ∨ p = (1, 3) ∨ p = (2, 3) := by
        simpa [allPairs] using hp
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact pair_step_ok g 0 1 hg (by decide) (hinj.ne (by decide))
      · exact pair_step_ok g 0 2 hg (by decide) (hinj.ne (by decide))
      · exact pair_step_ok g 0 3 hg (by decide) (hinj.ne (by decide))
      · exact pair_step_ok g 1 2 hg (by decide) (hinj.ne (by decide))
      · exact pair_step_ok g 1 3 hg (by decide) (hinj.ne (by decide))
      · exact pair_step_ok g 2 3 hg (by decide) (hinj.ne (by decide))
    · by_cases hg3 : g 3 = 2
      · right
        simp only [allowG3Eq2, decide_eq_true_eq]
        change 5 ≤ pairVal (h {0, 2}, h {0, 3}, h {1, 2}, h {1, 3}, h {2, 3})
          (apply4 (enc4 d) (1 : Fin 4).val) (apply4 (enc4 d) (3 : Fin 4).val)
        rw [apply4_enc4 d 1, apply4_enc4 d 3, pairVal_eq_h h h01 (d 1) (d 3) hd13_ne]
        have h7 := hg {0, 1, 2}
        have he : ({0, 1, 2} : Finset (Fin 4)) = Finset.univ.erase 3 := by decide
        rw [he, erase_img g hinj 3, hg3,
          show (Finset.univ.erase 2 : Finset (Fin 4)) = {0, 1, 3} by decide] at h7
        rw [← he, hT1] at h7
        omega
      · left
        rw [decide_eq_true_eq]
        change apply4 (enc4 g) (3 : Fin 4).val ≠ 2
        rw [apply4_enc4 g 3]
        intro hval
        exact hg3 (Fin.ext hval)
  have hex_b : ∃ b ∈ bijList.filter (bijOk v allowG3Eq2), apply4 b 0 == 1 := by
    obtain ⟨b, hb_adm, hb_lt⟩ := down {1, 2, 3} (by decide)
    have hb_inj : Function.Injective b := by
      by_contra hni
      obtain ⟨hb01, hbimg, _⟩ := noninj_props b hb_adm hni
      have heq : ({1, 2, 3} : Finset (Fin 4)).image b = Finset.univ.image b := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩
          fin_cases x
          · exact ⟨1, by decide, hb01.symm⟩
          · exact ⟨1, by decide, rfl⟩
          · exact ⟨2, by decide, rfl⟩
          · exact ⟨3, by decide, rfl⟩
      rw [heq, hbimg] at hb_lt; omega
    refine ⟨enc4 b, h_bij_mem b hb_adm hb_inj, ?_⟩
    rw [beq_iff_eq]
    change apply4 (enc4 b) (0 : Fin 4).val = 1
    rw [apply4_enc4 b 0]
    have h8 : h (({1, 2, 3} : Finset (Fin 4)).image b) = 8 := by
      have := hb_adm {1, 2, 3}; omega
    have he : ({1, 2, 3} : Finset (Fin 4)) = Finset.univ.erase 0 := by decide
    rw [he, erase_img b hb_inj 0] at h8
    have hb0 : b 0 = 1 := by
      rcases fin4_cases (b 0) with h0 | h1 | h2 | h3
      · rw [h0, ← he, hT3] at h8; omega
      · exact h1
      · rw [h2, show (Finset.univ.erase 2 : Finset (Fin 4)) = {0, 1, 3} by decide] at h8; omega
      · rw [h3, show (Finset.univ.erase 3 : Finset (Fin 4)) = {0, 1, 2} by decide] at h8; omega
    rw [hb0]; rfl
  have hex_c : ∃ c ∈ bijList.filter (bijOk v allowG3Eq2), apply4 c 1 == 3 := by
    obtain ⟨c, hc_adm, hc_lt⟩ := down {0, 2, 3} (by decide)
    have hc_inj : Function.Injective c := by
      by_contra hni
      obtain ⟨hc01, hcimg, _⟩ := noninj_props c hc_adm hni
      have heq : ({0, 2, 3} : Finset (Fin 4)).image c = Finset.univ.image c := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩
          fin_cases x
          · exact ⟨0, by decide, rfl⟩
          · exact ⟨0, by decide, hc01⟩
          · exact ⟨2, by decide, rfl⟩
          · exact ⟨3, by decide, rfl⟩
      rw [heq, hcimg, hT3, hT2] at hc_lt; omega
    refine ⟨enc4 c, h_bij_mem c hc_adm hc_inj, ?_⟩
    rw [beq_iff_eq]
    change apply4 (enc4 c) (1 : Fin 4).val = 3
    rw [apply4_enc4 c 1]
    have h7 : h (({0, 2, 3} : Finset (Fin 4)).image c) = 7 := by
      have := hc_adm {0, 2, 3}; omega
    have he : ({0, 2, 3} : Finset (Fin 4)) = Finset.univ.erase 1 := by decide
    rw [he, erase_img c hc_inj 1] at h7
    have hc1 : c 1 = 3 := by
      rcases fin4_cases (c 1) with h0 | h1 | h2 | h3
      · rw [h0, show (Finset.univ.erase 0 : Finset (Fin 4)) = {1, 2, 3} by decide, hT3] at h7; omega
      · rw [h1, ← he, hT2] at h7; omega
      · rw [h2, show (Finset.univ.erase 2 : Finset (Fin 4)) = {0, 1, 3} by decide] at h7; omega
      · exact h3
    rw [hc1]; rfl
  have hposs : configPossible v = true := by
    unfold configPossible
    rw [List.any_eq_true]
    refine ⟨enc4 d, h_rank3_mem d hd_adm hd_ni, ?_⟩
    dsimp only
    rw [Bool.and_eq_true, Bool.and_eq_true, List.any_eq_true, List.any_eq_true, List.all_eq_true]
    refine ⟨⟨hex_b, hex_c⟩, ?_⟩
    intro p hp
    rw [List.any_eq_true]
    have drop_pair : ∀ (x y : Fin 4), x ≠ y → ({x, y} : Finset (Fin 4)) ≠ {0, 1} →
        ∃ f ∈ rank3List.filter (rank3Ok v) ++ bijList.filter (bijOk v allowG3Eq2),
          decide (pairVal v (apply4 f x.val) (apply4 f y.val) < pairVal v x.val y.val) = true := by
      intro x y hxy hne01
      obtain ⟨f, hf_adm, hf_lt⟩ := down {x, y} (by rw [Finset.card_pair hxy]; omega)
      have hfx_ne : f x ≠ f y := by
        intro heq
        have h1 : (({x, y} : Finset (Fin 4)).image f).card ≤ 1 := by simp [heq]
        have hle1 : h {x, y} ≤ 1 := by
          have := hf_adm {x, y}; rw [(zero _).2 h1] at this; omega
        have hpos : 1 ≤ h {x, y} := by
          by_contra! h0
          have := (zero {x, y}).1 (by omega)
          rw [Finset.card_pair hxy] at this; omega
        exact hne01 (huniq1 {x, y} (Finset.card_pair hxy) (by omega))
      refine ⟨enc4 f, ?_, ?_⟩
      · rw [List.mem_append]
        by_cases hinj : Function.Injective f
        · right; exact h_bij_mem f hf_adm hinj
        · left; exact h_rank3_mem f hf_adm hinj
      · rw [decide_eq_true_eq]
        dsimp only [v]
        rw [apply4_enc4 f x, apply4_enc4 f y,
          pairVal_eq_h h h01 (f x) (f y) hfx_ne, pairVal_eq_h h h01 x y hxy]
        simpa [Finset.image_insert] using hf_lt
    have hcases : p = (0, 2) ∨ p = (0, 3) ∨ p = (1, 2) ∨ p = (1, 3) ∨ p = (2, 3) := by
      simpa [otherPairs] using hp
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact drop_pair 0 2 (by decide) (by decide)
    · exact drop_pair 0 3 (by decide) (by decide)
    · exact drop_pair 1 2 (by decide) (by decide)
    · exact drop_pair 1 3 (by decide) (by decide)
    · exact drop_pair 2 3 (by decide) (by decide)
  have hfalse : configPossible v = false := by
    have hall := List.all_eq_true.mp no_valid_n4_config v (mem_allConfigs_of_perm hv_perm)
    simpa using hall
  rw [hposs] at hfalse
  exact Bool.noConfusion hfalse

/-- The `n = 4` case: every height function on `Fin 4` satisfies `h univ ≤ 9`. -/
private theorem cerny_n4 (h : Finset (Fin 4) → ℕ)
    (zero : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (mono : Monotone h)
    (down : ∀ S, 1 < S.card → ∃ f : Fin 4 → Fin 4,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) :
    h Finset.univ ≤ 9 := by
  classical
  by_contra! h10
  have hpair_le : ∀ S : Finset (Fin 4), S.card ≤ 2 → h S ≤ 6 := fun S hS => by
    have := pair_height_le h zero down S hS
    norm_num [Nat.choose] at this
    exact this
  have hex1 : ∃ P : Finset (Fin 4), P.card = 2 ∧ h P = 1 := by
    obtain ⟨f, hf, hlt⟩ := down Finset.univ (by decide)
    have hni : ¬ Function.Injective f := by
      intro hinj
      have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
      have himg : Finset.univ.image f = Finset.univ := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact hsurj y
      rw [himg] at hlt; omega
    have hpair : ∃ x y : Fin 4, x ≠ y ∧ f x = f y := by
      by_contra! hall
      exact hni fun x y hxy => by_contra fun hne => hall x y hne hxy
    obtain ⟨x, y, hxy, hfxy⟩ := hpair
    refine ⟨{x, y}, Finset.card_pair hxy, ?_⟩
    have hle1 : h {x, y} ≤ 1 := by
      have := hf {x, y}
      have h1 : (({x, y} : Finset (Fin 4)).image f).card ≤ 1 := by simp [hfxy]
      rw [(zero _).2 h1] at this; omega
    have hge1 : 1 ≤ h {x, y} := by
      by_contra! h0
      have := (zero {x, y}).1 (by omega)
      rw [Finset.card_pair hxy] at this; omega
    omega
  have huniq : ∀ P₁ P₂ : Finset (Fin 4), P₁.card = 2 → P₂.card = 2 →
      h P₁ = 1 → h P₂ = 1 → P₁ = P₂ := by
    intro P₁ P₂ hP₁c hP₂c hP₁ hP₂
    by_contra hne
    have hp5 : ∀ S : Finset (Fin 4), S.card ≤ 2 → h S ≤ 5 := fun S hS => by
      have := pair_height_le_sub_one h zero down hne hP₁c hP₂c hP₁ hP₂ S hS
      norm_num [Nat.choose] at this
      exact this
    have htriple_of_sub : ∀ (P T : Finset (Fin 4)), P.card = 2 → h P = 1 →
        T.card = 3 → P ⊆ T → h T ≤ 6 := by
      intro P T hPc hP hTc hPT
      obtain ⟨f, hf, hlt⟩ := down P (by omega)
      have h0 : h (P.image f) = 0 := by omega
      have hPimg1 : (P.image f).card ≤ 1 := (zero _).1 h0
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hPc
      have hfxy : f x = f y := by
        apply Finset.card_le_one.mp hPimg1
        · exact Finset.mem_image_of_mem f (by simp)
        · exact Finset.mem_image_of_mem f (by simp)
      have hxT : x ∈ T := hPT (by simp)
      have hyT : y ∈ T := hPT (by simp)
      have himg_eq : T.image f = (T.erase x).image f := by
        ext z
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨w, hw, rfl⟩
          by_cases hwx : w = x
          · subst hwx; exact ⟨y, ⟨hxy.symm, hyT⟩, hfxy.symm⟩
          · exact ⟨w, ⟨hwx, hw⟩, rfl⟩
        · rintro ⟨w, ⟨_, hw⟩, rfl⟩; exact ⟨w, hw, rfl⟩
      have hcard2 : (T.image f).card ≤ 2 := by
        rw [himg_eq]
        have := Finset.card_image_le (s := T.erase x) (f := f)
        rw [Finset.card_erase_of_mem hxT, hTc] at this
        omega
      have := hf T
      have := hp5 (T.image f) hcard2
      omega
    have hatmost1 : ∀ U V : Finset (Fin 4), U.card = 3 → V.card = 3 →
        6 < h U → 6 < h V → U = V := by
      intro U V hUc hVc hU hV
      have hnotU1 : ¬ P₁ ⊆ U := fun hsub => by have := htriple_of_sub P₁ U hP₁c hP₁ hUc hsub; omega
      have hnotU2 : ¬ P₂ ⊆ U := fun hsub => by have := htriple_of_sub P₂ U hP₂c hP₂ hUc hsub; omega
      have hnotV1 : ¬ P₁ ⊆ V := fun hsub => by have := htriple_of_sub P₁ V hP₁c hP₁ hVc hsub; omega
      have hnotV2 : ¬ P₂ ⊆ V := fun hsub => by have := htriple_of_sub P₂ V hP₂c hP₂ hVc hsub; omega
      have hex_erase : ∀ W : Finset (Fin 4), W.card = 3 → ∃ u : Fin 4, W = Finset.univ.erase u := by
        intro W hWc
        have hc : (Finset.univ \ W).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp [hWc]
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
        refine ⟨u, ?_⟩
        ext z
        constructor
        · intro hz
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ z⟩
          intro rfl
          have : z ∈ Finset.univ \ W := by rw [hu]; simp
          exact (Finset.mem_sdiff.mp this).2 hz
        · intro hz
          by_contra hnot
          have : z ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩
          rw [hu, Finset.mem_singleton] at this
          exact (Finset.mem_erase.mp hz).1 this
      obtain ⟨u, rfl⟩ := hex_erase U hUc
      obtain ⟨v, rfl⟩ := hex_erase V hVc
      by_cases huv : u = v
      · rw [huv]
      · exfalso
        have hu1 : u ∈ P₁ := by
          by_contra hnu; exact hnotU1 fun z hz => Finset.mem_erase.mpr ⟨fun e => hnu (e ▸ hz), Finset.mem_univ z⟩
        have hv1 : v ∈ P₁ := by
          by_contra hnv; exact hnotV1 fun z hz => Finset.mem_erase.mpr ⟨fun e => hnv (e ▸ hz), Finset.mem_univ z⟩
        have hu2 : u ∈ P₂ := by
          by_contra hnu; exact hnotU2 fun z hz => Finset.mem_erase.mpr ⟨fun e => hnu (e ▸ hz), Finset.mem_univ z⟩
        have hv2 : v ∈ P₂ := by
          by_contra hnv; exact hnotV2 fun z hz => Finset.mem_erase.mpr ⟨fun e => hnv (e ▸ hz), Finset.mem_univ z⟩
        exact hne (by
          have hsub1 : ({u, v} : Finset (Fin 4)) ⊆ P₁ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hsub2 : ({u, v} : Finset (Fin 4)) ⊆ P₂ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have heq1 : ({u, v} : Finset (Fin 4)) = P₁ :=
            Finset.eq_of_subset_of_card_le hsub1 (by rw [hP₁c, Finset.card_pair huv])
          have heq2 : ({u, v} : Finset (Fin 4)) = P₂ :=
            Finset.eq_of_subset_of_card_le hsub2 (by rw [hP₂c, Finset.card_pair huv])
          exact heq1.symm.trans heq2)
    have hall_le7 : ∀ T : Finset (Fin 4), T.card ≤ 3 → h T ≤ 7 := by
      intro T hT
      by_cases hT2 : T.card ≤ 2
      · exact (hp5 T hT2).trans (by omega)
      have hT3 : T.card = 3 := by omega
      by_contra! hgt7
      obtain ⟨f, hf, hlt⟩ := down T (by omega)
      have hstep := hf T
      have himg_gt6 : 6 < h (T.image f) := by omega
      have himg_le3 : (T.image f).card ≤ 3 := Finset.card_image_le.trans hT3.le
      have himg_eq3 : (T.image f).card = 3 := by
        by_contra hne3
        have := hp5 (T.image f) (by omega)
        omega
      have heqT : T.image f = T := hatmost1 (T.image f) T himg_eq3 hT3 himg_gt6 (by omega)
      rw [heqT] at hlt
      omega
    obtain ⟨f, hf, hlt⟩ := down Finset.univ (by decide)
    have hlt4 : (Finset.univ.image f).card ≤ 3 := by
      by_contra! hge4
      have heq : Finset.univ.image f = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp at hge4 ⊢; omega)
      rw [heq] at hlt; omega
    have := hf Finset.univ
    have := hall_le7 (Finset.univ.image f) hlt4
    omega
  obtain ⟨P₁, hP₁c, hP₁⟩ := hex1
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP₁c
  have hex_e1 : ∃ e : Fin 4 ≃ Fin 4, e 0 = x ∧ e 1 = y := by
    let e0 : Fin 4 ≃ Fin 4 := Equiv.swap 0 x
    let e1 : Fin 4 ≃ Fin 4 := Equiv.swap 1 (e0.symm y)
    refine ⟨e1.trans e0, ?_, ?_⟩
    · have hne : e0.symm y ≠ 0 := by
        intro heq
        have hyx : y = x := by
          have := congrArg e0 heq
          simpa [e0] using this
        exact hxy hyx.symm
      change e0 (e1 0) = x
      have h10 : e1 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hne.symm
      rw [h10]
      exact Equiv.swap_apply_left 0 x
    · change e0 (e1 1) = y
      rw [Equiv.swap_apply_left]
      exact e0.apply_symm_apply y
  obtain ⟨e1, he10, he11⟩ := hex_e1
  -- Transport h by e1 to h1.
  let h1 := hTransport e1 h
  obtain ⟨zero1, mono1, down1, huniv1⟩ := transport_equiv e1 h zero mono down
  change ∀ S, h1 S = 0 ↔ S.card ≤ 1 at zero1
  change Monotone h1 at mono1
  change ∀ S, 1 < S.card → ∃ f : Fin 4 → Fin 4, (∀ T, h1 T ≤ h1 (T.image f) + 1) ∧ h1 (S.image f) < h1 S at down1
  change h1 Finset.univ = h Finset.univ at huniv1
  have h1_10 : 10 ≤ h1 Finset.univ := by omega
  have h1_pair_le : ∀ S : Finset (Fin 4), S.card ≤ 2 → h1 S ≤ 6 := fun S hS => by
    have := pair_height_le h1 zero1 down1 S hS
    norm_num [Nat.choose] at this
    exact this
  have h1_01 : h1 {0, 1} = 1 := by
    change h (({0, 1} : Finset (Fin 4)).image e1) = 1
    simpa [Finset.image_insert, he10, he11] using hP₁
  have h1_uniq : ∀ P : Finset (Fin 4), P.card = 2 → h1 P = 1 → P = {0, 1} := by
    intro P hPc hP
    have hPe : (P.image e1).card = 2 := by rw [Finset.card_image_of_injective P e1.injective, hPc]
    have heq : P.image e1 = {x, y} := huniq (P.image e1) {x, y} hPe (Finset.card_pair hxy) hP hP₁
    have h01e : ({0, 1} : Finset (Fin 4)).image e1 = {x, y} := by
      simp [Finset.image_insert, he10, he11]
    exact Finset.image_injective e1.injective (heq.trans h01e.symm)
  have h1_le7 : h1 {0, 1, 2} ≤ 7 ∧ h1 {0, 1, 3} ≤ 7 := by
    obtain ⟨f, hf, hlt⟩ := down1 {0, 1} (by decide)
    have h0 : h1 (({0, 1} : Finset (Fin 4)).image f) = 0 := by omega
    have h1c : (({0, 1} : Finset (Fin 4)).image f).card ≤ 1 := (zero1 _).1 h0
    have hf01 : f 0 = f 1 := by
      apply Finset.card_le_one.mp h1c
      · exact Finset.mem_image_of_mem f (by simp)
      · exact Finset.mem_image_of_mem f (by simp)
    constructor
    · have himg : ({0, 1, 2} : Finset (Fin 4)).image f = {f 1, f 2} := by ext z; simp [hf01]
      have := hf {0, 1, 2}; rw [himg] at this
      have := h1_pair_le {f 1, f 2} Finset.card_le_two
      omega
    · have himg : ({0, 1, 3} : Finset (Fin 4)).image f = {f 1, f 3} := by ext z; simp [hf01]
      have := hf {0, 1, 3}; rw [himg] at this
      have := h1_pair_le {f 1, f 3} Finset.card_le_two
      omega
  have h1_ge9 : 9 ≤ h1 {1, 2, 3} ∨ 9 ≤ h1 {0, 2, 3} := by
    obtain ⟨f, hf, hlt⟩ := down1 Finset.univ (by decide)
    have hstep := hf Finset.univ
    have h9 : 9 ≤ h1 (Finset.univ.image f) := by omega
    have hle3 : (Finset.univ.image f).card ≤ 3 := by
      by_contra! hge4
      have heq : Finset.univ.image f = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp at hge4 ⊢; omega)
      rw [heq] at hlt; omega
    have hc3 : (Finset.univ.image f).card = 3 := by
      by_contra hne3
      have := h1_pair_le (Finset.univ.image f) (by omega); omega
    rcases triple_cases (Finset.univ.image f) hc3 with hT | hT | hT | hT <;> rw [hT] at h9
    · left; exact h9
    · right; exact h9
    · omega
    · omega
  -- Swap 0 ↔ 1 if needed so h2 {1, 2, 3} ≥ 9.
  let e2 : Fin 4 ≃ Fin 4 := if 9 ≤ h1 {1, 2, 3} then Equiv.refl _ else Equiv.swap 0 1
  let h2 := hTransport e2 h1
  obtain ⟨zero2, mono2, down2, huniv2⟩ := transport_equiv e2 h1 zero1 mono1 down1
  change ∀ S, h2 S = 0 ↔ S.card ≤ 1 at zero2
  change Monotone h2 at mono2
  change ∀ S, 1 < S.card → ∃ f : Fin 4 → Fin 4, (∀ T, h2 T ≤ h2 (T.image f) + 1) ∧ h2 (S.image f) < h2 S at down2
  change h2 Finset.univ = h1 Finset.univ at huniv2
  have h2_10 : 10 ≤ h2 Finset.univ := by omega
  have h2_pair_le : ∀ S : Finset (Fin 4), S.card ≤ 2 → h2 S ≤ 6 := fun S hS => by
    have := pair_height_le h2 zero2 down2 S hS
    norm_num [Nat.choose] at this
    exact this
  have he2_01 : ({0, 1} : Finset (Fin 4)).image e2 = {0, 1} := by
    dsimp only [e2]; split_ifs <;> decide
  have h2_01 : h2 {0, 1} = 1 := by change h1 (({0, 1} : Finset (Fin 4)).image e2) = 1; rw [he2_01, h1_01]
  have h2_uniq : ∀ P : Finset (Fin 4), P.card = 2 → h2 P = 1 → P = {0, 1} := by
    intro P hPc hP
    have hPe : (P.image e2).card = 2 := by rw [Finset.card_image_of_injective P e2.injective, hPc]
    exact Finset.image_injective e2.injective ((h1_uniq (P.image e2) hPe hP).trans he2_01.symm)
  have h2_le7 : h2 {0, 1, 2} ≤ 7 ∧ h2 {0, 1, 3} ≤ 7 := by
    change h1 (({0, 1, 2} : Finset (Fin 4)).image e2) ≤ 7 ∧ h1 (({0, 1, 3} : Finset (Fin 4)).image e2) ≤ 7
    dsimp only [e2]
    split_ifs
    · simpa using h1_le7
    · have hA : ({0, 1, 2} : Finset (Fin 4)).image (Equiv.swap (0 : Fin 4) 1) = {0, 1, 2} := by decide
      have hB : ({0, 1, 3} : Finset (Fin 4)).image (Equiv.swap (0 : Fin 4) 1) = {0, 1, 3} := by decide
      rw [hA, hB]; exact h1_le7
  have h2_T3_ge9 : 9 ≤ h2 {1, 2, 3} := by
    change 9 ≤ h1 (({1, 2, 3} : Finset (Fin 4)).image e2)
    dsimp only [e2]
    split_ifs with hcond
    · simpa using hcond
    · have hA : ({1, 2, 3} : Finset (Fin 4)).image (Equiv.swap (0 : Fin 4) 1) = {0, 2, 3} := by decide
      rw [hA]
      rcases h1_ge9 with hL | hR
      · exact (hcond hL).elim
      · exact hR
  have h2_T2_ge8 : 8 ≤ h2 {0, 2, 3} ∧ h2 {0, 2, 3} < h2 {1, 2, 3} := by
    obtain ⟨f, hf, hlt⟩ := down2 {1, 2, 3} (by decide)
    have hstep := hf {1, 2, 3}
    have h8 : 8 ≤ h2 (({1, 2, 3} : Finset (Fin 4)).image f) := by omega
    have hc3 : (({1, 2, 3} : Finset (Fin 4)).image f).card = 3 := by
      have hle3 : (({1, 2, 3} : Finset (Fin 4)).image f).card ≤ 3 :=
        Finset.card_image_le.trans (by decide)
      by_contra hne3; have := h2_pair_le (({1, 2, 3} : Finset (Fin 4)).image f) (by omega); omega
    rcases triple_cases _ hc3 with hT | hT | hT | hT <;> rw [hT] at h8 hlt
    · omega
    · exact ⟨h8, hlt⟩
    · omega
    · omega
  have h2_T1_7 : (h2 {0, 1, 2} = 7 ∨ h2 {0, 1, 3} = 7) ∧ h2 {0, 2, 3} = 8 := by
    obtain ⟨f, hf, hlt⟩ := down2 {0, 2, 3} (by decide)
    have hstep := hf {0, 2, 3}
    have h7 : 7 ≤ h2 (({0, 2, 3} : Finset (Fin 4)).image f) := by omega
    have hc3 : (({0, 2, 3} : Finset (Fin 4)).image f).card = 3 := by
      have hle3 : (({0, 2, 3} : Finset (Fin 4)).image f).card ≤ 3 :=
        Finset.card_image_le.trans (by decide)
      by_contra hne3; have := h2_pair_le (({0, 2, 3} : Finset (Fin 4)).image f) (by omega); omega
    rcases triple_cases _ hc3 with hT | hT | hT | hT <;> rw [hT] at h7 hlt hstep
    · omega
    · omega
    · exact ⟨Or.inr (by omega), by omega⟩
    · exact ⟨Or.inl (by omega), by omega⟩
  have h2_T3_eq9 : h2 {1, 2, 3} = 9 := by
    obtain ⟨f, hf, hlt⟩ := down2 {1, 2, 3} (by decide)
    have hstep := hf {1, 2, 3}
    have hle8 : h2 (({1, 2, 3} : Finset (Fin 4)).image f) ≤ 8 := by
      by_contra! hgt8
      have hc3 : (({1, 2, 3} : Finset (Fin 4)).image f).card = 3 := by
        have hle3 : (({1, 2, 3} : Finset (Fin 4)).image f).card ≤ 3 :=
          Finset.card_image_le.trans (by decide)
        by_contra hne3; have := h2_pair_le (({1, 2, 3} : Finset (Fin 4)).image f) (by omega); omega
      rcases triple_cases _ hc3 with hT | hT | hT | hT <;> rw [hT] at hgt8 hlt <;> omega
    omega
  have h2_univ_eq10 : h2 Finset.univ = 10 := by
    obtain ⟨f, hf, hlt⟩ := down2 Finset.univ (by decide)
    have hstep := hf Finset.univ
    have hle9 : h2 (Finset.univ.image f) ≤ 9 := by
      have hle3 : (Finset.univ.image f).card ≤ 3 := by
        by_contra! hge4
        have heq : Finset.univ.image f = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp at hge4 ⊢; omega)
        rw [heq] at hlt; omega
      by_cases h2c : (Finset.univ.image f).card ≤ 2
      · exact (h2_pair_le _ h2c).trans (by omega)
      have hc3 : (Finset.univ.image f).card = 3 := by omega
      rcases triple_cases _ hc3 with hT | hT | hT | hT <;> rw [hT] <;> omega
    omega
  -- Swap 2 ↔ 3 if needed so h3 {0, 1, 2} = 7.
  let e3 : Fin 4 ≃ Fin 4 := if h2 {0, 1, 2} = 7 then Equiv.refl _ else Equiv.swap 2 3
  let h3 := hTransport e3 h2
  obtain ⟨zero3, _, down3, huniv3⟩ := transport_equiv e3 h2 zero2 mono2 down2
  change ∀ S, h3 S = 0 ↔ S.card ≤ 1 at zero3
  change ∀ S, 1 < S.card → ∃ f : Fin 4 → Fin 4, (∀ T, h3 T ≤ h3 (T.image f) + 1) ∧ h3 (S.image f) < h3 S at down3
  change h3 Finset.univ = h2 Finset.univ at huniv3
  have h3_pair_le : ∀ S : Finset (Fin 4), S.card ≤ 2 → h3 S ≤ 6 := fun S hS => by
    have := pair_height_le h3 zero3 down3 S hS
    norm_num [Nat.choose] at this
    exact this
  have h3_univ : h3 Finset.univ = 10 := huniv3.trans h2_univ_eq10
  have h3_rank3 : ∀ f : Fin 4 → Fin 4, (∀ T, h3 T ≤ h3 (T.image f) + 1) →
      3 ≤ (Finset.univ.image f).card := by
    intro f hf
    by_contra! hle2
    have := h3_pair_le (Finset.univ.image f) (by omega)
    have := hf Finset.univ
    omega
  have he3_01 : ({0, 1} : Finset (Fin 4)).image e3 = {0, 1} := by
    dsimp only [e3]; split_ifs <;> decide
  have he3_123 : ({1, 2, 3} : Finset (Fin 4)).image e3 = {1, 2, 3} := by
    dsimp only [e3]; split_ifs <;> decide
  have he3_023 : ({0, 2, 3} : Finset (Fin 4)).image e3 = {0, 2, 3} := by
    dsimp only [e3]; split_ifs <;> decide
  have h3_01 : h3 {0, 1} = 1 := by change h2 (({0, 1} : Finset (Fin 4)).image e3) = 1; rw [he3_01, h2_01]
  have h3_T3 : h3 {1, 2, 3} = 9 := by change h2 (({1, 2, 3} : Finset (Fin 4)).image e3) = 9; rw [he3_123, h2_T3_eq9]
  have h3_T2 : h3 {0, 2, 3} = 8 := by change h2 (({0, 2, 3} : Finset (Fin 4)).image e3) = 8; rw [he3_023, h2_T1_7.2]
  have h3_T1 : h3 {0, 1, 2} = 7 := by
    change h2 (({0, 1, 2} : Finset (Fin 4)).image e3) = 7
    dsimp only [e3]
    split_ifs with hcond
    · simpa using hcond
    · have hA : ({0, 1, 2} : Finset (Fin 4)).image (Equiv.swap (2 : Fin 4) 3) = {0, 1, 3} := by decide
      rw [hA]
      rcases h2_T1_7.1 with hL | hR
      · exact (hcond hL).elim
      · exact hR
  have h3_uniq : ∀ P : Finset (Fin 4), P.card = 2 → h3 P = 1 → P = {0, 1} := by
    intro P hPc hP
    have hPe : (P.image e3).card = 2 := by rw [Finset.card_image_of_injective P e3.injective, hPc]
    exact Finset.image_injective e3.injective ((h2_uniq (P.image e3) hPe hP).trans he3_01.symm)
  exact n4_normalized_false h3 zero3 down3 h3_pair_le h3_rank3 h3_uniq
    h3_01 h3_T3 h3_T2 h3_T1 h3_univ

end CernySmallN4

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R3_H1_R1.H1 := by
  intro n hn h zero mono _ down
  classical
  by_cases h1 : n ≤ 1
  · have hc : (Finset.univ : Finset (Fin n)).card ≤ 1 := by simp; omega
    rw [(zero Finset.univ).2 hc]
    exact Nat.zero_le _
  have h234 : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases h234 with rfl | rfl | rfl
  · obtain ⟨f, hf, hlt⟩ := down Finset.univ (by decide)
    have hne : Finset.univ.image f ≠ Finset.univ := fun heq => by rw [heq] at hlt; omega
    have hlt2 : (Finset.univ.image f).card < 2 := by
      by_contra! hge2
      exact hne (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp at hge2 ⊢; omega))
    have h0 : h (Finset.univ.image f) = 0 := (zero _).2 (by omega)
    have := hf Finset.univ
    omega
  · obtain ⟨f, hf, hlt⟩ := down Finset.univ (by decide)
    have hne : Finset.univ.image f ≠ Finset.univ := fun heq => by rw [heq] at hlt; omega
    have hle2 : (Finset.univ.image f).card ≤ 2 := by
      by_contra! hge3
      exact hne (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp at hge3 ⊢; omega))
    have hpair := OMA.R_CernyConjecture_cerny_conjecture_R3_H1_R1.pair_height_le
      h zero down (Finset.univ.image f) hle2
    have hstep := hf Finset.univ
    norm_num [Nat.choose] at hpair hstep ⊢
    omega
  · exact CernySmallN4.cerny_n4 h zero mono down
