import OMAReductions.R_Erdos1178_erdos_1178_R2

/-!
Copyright GWDx and open-math-agents contributors. License: Apache-2.0.
The two extremal estimates below reuse GWDx’s registered proofs in the same repository:
* proofs/Erdos1178.erdos_1178.R1.H1.lean at 1b525b8a235f50f72c60df4a197b70921d45d166
* proofs/Erdos1178.erdos_1178.R1.H2.lean at d5975d66f442d196d6cb64fb4a27e915364ec751
Their theorem identifiers and statement wrappers are adapted for the R2 import.
Our final step proves the exact three-edge threshold by taking the infimum.
-/

open Filter Asymptotics


/-!
The Brown–Erdős–Sós lower bound by random selection and deletion.
Color the possible edges with `D` labels and keep those with label zero.
Finite double counting gives the average of the retained edge count minus
the number of forbidden configurations. Deleting one edge from each of
those configurations gives an admissible hypergraph.
-/

open Asymptotics Filter Finset
open scoped Classical

namespace Erdos1178H1

section Alteration

variable {ι : Type*} [DecidableEq ι]

/-- Removing one member of each forbidden set contained in a sample costs at most one element
per such set. -/
private theorem delete_forbidden (B : Finset (Finset ι)) (U : Finset ι)
    (hB : ∀ C ∈ B, C.Nonempty) : ∃ H : Finset ι,
    U.card - (B.filter (· ⊆ U)).card ≤ H.card ∧ ∀ C ∈ B, ¬ C ⊆ H := by
  let badU := B.filter (· ⊆ U)
  let doomed := badU.biUnion fun C ↦ if h : C ∈ B then {(hB C h).choose} else ∅
  refine ⟨U \ doomed, ?_, ?_⟩
  · have hdoomed : doomed.card ≤ badU.card := by
      simpa only [Nat.mul_one] using card_biUnion_le_card_mul badU
        (fun C ↦ if h : C ∈ B then {(hB C h).choose} else ∅) 1
        (fun C hC ↦ by simp [(mem_filter.mp hC).1])
    have hi : (U ∩ doomed).card ≤ doomed.card := card_le_card inter_subset_right
    have hs := card_sdiff_add_card_inter U doomed
    change U.card - badU.card ≤ (U \ doomed).card
    omega
  · intro C hC hsub
    have hbad : C ∈ badU := mem_filter.mpr ⟨hC, hsub.trans sdiff_subset⟩
    have hx : (hB C hC).choose ∈ doomed := mem_biUnion.mpr
      ⟨C, hbad, by simp [hC]⟩
    exact (mem_sdiff.mp (hsub (hB C hC).choose_spec)).2 hx

variable [Fintype ι]

private def selected {D : ℕ} (z : Fin D) (f : ι → Fin D) : Finset ι :=
  univ.filter fun i ↦ f i = z

/-- Prescribing the label on a set of coordinates leaves all other coordinates free. -/
private theorem card_labelings {D : ℕ} (z : Fin D) (C : Finset ι) :
    ((univ : Finset (ι → Fin D)).filter fun f ↦ C ⊆ selected z f).card =
      D ^ (Fintype.card ι - C.card) := by
  have hpi : ((univ : Finset (ι → Fin D)).filter fun f ↦ C ⊆ selected z f) =
      Fintype.piFinset (fun i : ι ↦ if i ∈ C then {z} else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf i
      by_cases hi : i ∈ C
      · simpa [hi] using (mem_filter.mp (hf hi)).2
      · simp [hi]
    · intro hf i hi
      exact mem_filter.mpr ⟨mem_univ i, by simpa [hi] using hf i⟩
  rw [hpi, Fintype.card_piFinset]
  simp only [apply_ite, card_singleton, card_univ, Fintype.card_fin]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  have hn : (univ.filter fun i : ι ↦ i ∉ C) = Cᶜ := by ext i; simp
  rw [hn, card_compl]

private theorem sum_containment {D : ℕ} (hD : 0 < D) (z : Fin D) (C : Finset ι) :
    (∑ f : ι → Fin D, if C ⊆ selected z f then (1 : ℝ) else 0) =
      (Fintype.card (ι → Fin D) : ℝ) / (D : ℝ) ^ C.card := by
  rw [sum_boole, card_labelings z C]
  apply (eq_div_iff (pow_ne_zero _ (by exact_mod_cast hD.ne'))).mpr
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, ← pow_add,
    Nat.sub_add_cancel (Finset.card_le_univ C)]

/-- A finite averaging form of the probabilistic deletion argument. -/
private theorem alteration (B : Finset (Finset ι)) {e D : ℕ}
    (he : 0 < e) (hD : 0 < D) (hB : ∀ C ∈ B, C.card = e) :
    ∃ H : Finset ι,
      (Fintype.card ι : ℝ) / D - (B.card : ℝ) / (D : ℝ) ^ e ≤ (H.card : ℝ) ∧
      ∀ C ∈ B, ¬ C ⊆ H := by
  let z : Fin D := ⟨0, hD⟩
  let A := Fintype.card (ι → Fin D)
  let bad (f : ι → Fin D) := B.filter (· ⊆ selected z f)
  have edgeSum : (∑ f : ι → Fin D, ((selected z f).card : ℝ)) =
      (A : ℝ) * ((Fintype.card ι : ℝ) / D) := by
    calc
      _ = ∑ f : ι → Fin D, ∑ i : ι, if ({i} : Finset ι) ⊆ selected z f then (1 : ℝ) else 0 := by
        simp only [singleton_subset_iff, selected, mem_filter, mem_univ, true_and, sum_boole]
      _ = ∑ i : ι, ∑ f : ι → Fin D, if ({i} : Finset ι) ⊆ selected z f then (1 : ℝ) else 0 :=
        sum_comm
      _ = _ := by
        simp_rw [sum_containment hD]
        simp only [card_singleton, pow_one, sum_const, card_univ, nsmul_eq_mul, A]
        ring
  have badSum : (∑ f : ι → Fin D, ((bad f).card : ℝ)) =
      (A : ℝ) * ((B.card : ℝ) / (D : ℝ) ^ e) := by
    calc
      _ = ∑ f : ι → Fin D, ∑ C ∈ B, if C ⊆ selected z f then (1 : ℝ) else 0 := by
        simp only [sum_boole, bad]
      _ = ∑ C ∈ B, ∑ f : ι → Fin D, if C ⊆ selected z f then (1 : ℝ) else 0 := sum_comm
      _ = ∑ _C ∈ B, (A : ℝ) / (D : ℝ) ^ e :=
        sum_congr rfl fun C hC ↦ by rw [sum_containment hD, hB C hC]
      _ = _ := by
        simp only [sum_const, nsmul_eq_mul]
        ring
  let avg : ℝ := (Fintype.card ι : ℝ) / D - (B.card : ℝ) / (D : ℝ) ^ e
  have total : (∑ f : ι → Fin D, (((selected z f).card : ℝ) - ((bad f).card : ℝ))) =
      (A : ℝ) * avg := by rw [sum_sub_distrib, edgeSum, badSum, mul_sub]
  have exists_sample : ∃ f : ι → Fin D, avg ≤ ((selected z f).card : ℝ) - ((bad f).card : ℝ) := by
    by_contra! hn
    have hne : (univ : Finset (ι → Fin D)).Nonempty := ⟨fun _ ↦ z, mem_univ _⟩
    have hlt : (∑ f : ι → Fin D, (((selected z f).card : ℝ) - ((bad f).card : ℝ))) <
        ∑ _f : ι → Fin D, avg :=
      sum_lt_sum_of_nonempty hne (fun f _ ↦ hn f)
    rw [total, sum_const, card_univ, nsmul_eq_mul] at hlt
    exact (lt_irrefl _) hlt
  obtain ⟨f, hf⟩ := exists_sample
  have hne : ∀ C ∈ B, C.Nonempty := fun C hC ↦ card_pos.mp (by rwa [hB C hC])
  obtain ⟨H, hH, hfree⟩ := delete_forbidden B (selected z f) hne
  refine ⟨H, hf.trans ?_, hfree⟩
  have hadd : (selected z f).card ≤ H.card + (bad f).card := by
    change (selected z f).card - (bad f).card ≤ H.card at hH
    omega
  have hre : ((selected z f).card : ℝ) ≤ (H.card : ℝ) + ((bad f).card : ℝ) := by
    exact_mod_cast hadd
  linarith

end Alteration

/-- A uniform lower bound for the number of candidate edges once the ground set is large. -/
private theorem choose_lower {r n : ℕ} (hn : 2 * r ≤ n) :
    (n : ℝ) ^ r ≤ ((2 : ℝ) ^ r * r.factorial) * (n.choose r : ℝ) := by
  have hs : (n : ℝ) ≤ 2 * ((n + 1 - r : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n + 1 - r) by omega)
  have hf := (div_le_iff₀ (by positivity : (0 : ℝ) < r.factorial)).mp
    (Nat.pow_le_choose (α := ℝ) r n)
  calc
    _ ≤ (2 * ((n + 1 - r : ℕ) : ℝ)) ^ r := pow_le_pow_left₀ (by positivity) hs _
    _ = 2 ^ r * ((n + 1 - r : ℕ) : ℝ) ^ r := mul_pow _ _ _
    _ ≤ 2 ^ r * ((n.choose r : ℝ) * r.factorial) := by gcongr
    _ = _ := by ring

/-- With a fixed scale factor in the label count, both terms in the alteration bound have
quadratic order. Choose the scale so that the bad configurations contribute at most half. -/
private theorem numerical_bound {r e n B M : ℕ}
    (hr : 2 ≤ r) (he : 2 ≤ e) (hn : 0 < n) (hnr : 2 * r ≤ n)
    {K : ℕ} (hB : B ≤ n ^ ((r - 2) * e + 2) * K)
    (hM : M = 2 * (2 ^ r * r.factorial) * (K + 1)) :
    (n : ℝ) ^ 2 / (2 * ((2 : ℝ) ^ r * r.factorial) * M) ≤
      (n.choose r : ℝ) / ↑(M * n ^ (r - 2)) -
        (B : ℝ) / (↑(M * n ^ (r - 2)) : ℝ) ^ e := by
  let A : ℝ := 2 ^ r * r.factorial
  have hA : 0 < A := by positivity
  have hm : (M : ℝ) = 2 * A * ((K : ℝ) + 1) := by
    rw [hM]
    push_cast
    rfl
  have hmpos : (0 : ℝ) < M := by rw [hm]; positivity
  have hmone : 1 ≤ (M : ℝ) := by
    have hmnat : 0 < M := by exact_mod_cast hmpos
    exact_mod_cast hmnat
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrpow : (n : ℝ) ^ r = (n : ℝ) ^ (r - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  have hchoose := choose_lower hnr
  change (n : ℝ) ^ r ≤ A * (n.choose r : ℝ) at hchoose
  rw [Nat.cast_mul, Nat.cast_pow]
  have hD : 0 < (M : ℝ) * (n : ℝ) ^ (r - 2) := by positivity
  have hedge : (n : ℝ) ^ 2 / (A * M) ≤
      (n.choose r : ℝ) / ((M : ℝ) * (n : ℝ) ^ (r - 2)) := by
    apply (div_le_div_iff₀ (mul_pos hA hmpos) hD).mpr
    calc
      _ = M * (n : ℝ) ^ r := by rw [hrpow]; ring
      _ ≤ M * (A * (n.choose r : ℝ)) := mul_le_mul_of_nonneg_left hchoose hmpos.le
      _ = _ := by ring
  have hbad : (B : ℝ) / ((M : ℝ) * (n : ℝ) ^ (r - 2)) ^ e ≤
      ((K : ℝ) / (M : ℝ) ^ e) * (n : ℝ) ^ 2 := by
    apply (div_le_iff₀ (pow_pos hD e)).mpr
    calc
      (B : ℝ) ≤ (n : ℝ) ^ ((r - 2) * e + 2) * K := by exact_mod_cast hB
      _ = _ := by
        rw [pow_add, pow_mul, mul_pow]
        field_simp
  have hsmall : (K : ℝ) / (M : ℝ) ^ e ≤ 1 / (2 * A * M) := by
    apply (div_le_div_iff₀ (pow_pos hmpos _) (by positivity)).mpr
    simp only [one_mul]
    have hkm : (K : ℝ) * (2 * A) ≤ M := by
      rw [hm]
      nlinarith only [hA]
    calc
      (K : ℝ) * (2 * A * M) = ((K : ℝ) * (2 * A)) * M := by ring
      _ ≤ (M : ℝ) * M := mul_le_mul_of_nonneg_right hkm hmpos.le
      _ = (M : ℝ) ^ 2 := (pow_two _).symm
      _ ≤ (M : ℝ) ^ e := pow_le_pow_right₀ hmone he
  have hbad' := hbad.trans (mul_le_mul_of_nonneg_right hsmall (sq_nonneg (n : ℝ)))
  have hdbl : (n : ℝ) ^ 2 / (A * M) = 2 * ((n : ℝ) ^ 2 / (2 * A * M)) := by
    field_simp
  change (n : ℝ) ^ 2 / (2 * A * M) ≤ _
  rw [hdbl] at hedge
  rw [one_div, mul_comm ((2 * A * (M : ℝ))⁻¹), ← div_eq_mul_inv] at hbad'
  linarith only [hedge, hbad']

private theorem extremal_lower {r e v : ℕ}
    (hr : 3 ≤ r) (he : 3 ≤ e) (hv : v ≤ (r - 2) * e + 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ 2 ≤ Hypergraph.configurationExtremalNumber n r v e := by
  let w := (r - 2) * e + 2
  let K := (w.choose r).choose e
  let M := 2 * (2 ^ r * r.factorial) * (K + 1)
  let c : ℝ := 1 / (2 * ((2 : ℝ) ^ r * r.factorial) * M)
  have hm : 0 < M := by dsimp [M]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (max w (2 * r))] with n hn
  have hnw : w ≤ n := (le_max_left _ _).trans hn
  have hnr : 2 * r ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < n := by omega
  let A := (univ : Finset (Fin n)).powersetCard r
  let inside (S : Finset (Fin n)) : Finset A := univ.filter fun a ↦ a.val ⊆ S
  let support := (univ : Finset (Fin n)).powersetCard w
  let bad := support.biUnion fun S ↦ (inside S).powersetCard e
  have hbad {F : Finset A} (hF : F ∈ bad) : F.card = e := by
    obtain ⟨S, _, hS⟩ := mem_biUnion.mp hF
    exact (mem_powersetCard.mp hS).2
  have hinside {S : Finset (Fin n)} (hS : S ∈ support) :
      (inside S).card ≤ w.choose r := by
    have hcard : S.card = w := (mem_powersetCard.mp hS).2
    rw [← hcard, ← card_powersetCard]
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro a ha
    have haS : a.val ⊆ S := (mem_filter.mp (show a ∈ inside S from ha)).2
    exact mem_powersetCard.mpr ⟨haS, (mem_powersetCard.mp a.property).2⟩
  have hcount : bad.card ≤ n ^ w * K := by
    refine (card_biUnion_le_card_mul support (fun S ↦ (inside S).powersetCard e) K ?_).trans ?_
    · intro S hS
      rw [card_powersetCard]
      exact Nat.choose_le_choose e (hinside hS)
    · apply Nat.mul_le_mul_right
      simpa [support, card_powersetCard] using Nat.choose_le_pow n w
  let D := M * n ^ (r - 2)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨H, hH, hfree⟩ := alteration bad (show 0 < e by omega) hD (fun _ ↦ hbad)
  have hCardA : Fintype.card A = n.choose r := by simp [A]
  rw [hCardA] at hH
  have hnum := numerical_bound (show 2 ≤ r by omega) (show 2 ≤ e by omega)
    hn0 hnr hcount (M := M) rfl
  have hsize : c * (n : ℝ) ^ 2 ≤ (H.card : ℝ) := by
    dsimp only [c]
    rw [div_mul_eq_mul_div, one_mul]
    exact hnum.trans hH
  let emb : A ↪ Finset (Fin n) := ⟨Subtype.val, Subtype.val_injective⟩
  let G := H.map emb
  have hG : ¬ G.ContainsSubgraph v e := by
    rintro ⟨S, hS, hSedges⟩
    obtain ⟨U, hSU, hU⟩ := exists_superset_card_eq (hS ▸ hv : S.card ≤ w)
      (by simpa using hnw)
    have hGedges : e ≤ (G.filter (· ⊆ U)).card :=
      hSedges.trans (card_le_card fun a ha ↦
        mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.trans hSU⟩)
    have hHedges : e ≤ (H.filter fun a : A ↦ a.val ⊆ U).card := by
      simpa [G, filter_map, Function.comp_def, emb] using hGedges
    obtain ⟨F, hF, hFe⟩ := exists_subset_card_eq hHedges
    have hFin : F ∈ bad := mem_biUnion.mpr
      ⟨U, mem_powersetCard.mpr ⟨subset_univ U, hU⟩,
        mem_powersetCard.mpr ⟨fun a ha ↦ mem_filter.mpr ⟨mem_univ a, (mem_filter.mp (hF ha)).2⟩, hFe⟩⟩
    exact hfree F hFin (hF.trans (filter_subset _ _))
  have hle : G.card ≤ Hypergraph.configurationExtremalNumber n r v e := by
    unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
    apply Finset.le_sup
    simp only [mem_filter, mem_powerset]
    exact ⟨fun a ha ↦ by
      obtain ⟨x, _, rfl⟩ := mem_map.mp ha
      exact x.property, hG⟩
  exact hsize.trans (by exact_mod_cast (show H.card ≤ _ from (card_map emb).symm ▸ hle))

end Erdos1178H1

private theorem estimate1 :
    ∀ r e : ℕ, 3 ≤ r → 3 ≤ e → ∀ v : ℕ, v ≤ (r - 2) * e + 2 →
    ¬ (fun n ↦ (Hypergraph.configurationExtremalNumber n r v e : ℝ))
      =o[atTop] (fun n ↦ (n : ℝ) ^ 2) := by
  intro r e hr he v hv ho
  obtain ⟨c, hc, hlower⟩ := Erdos1178H1.extremal_lower hr he hv
  have hupper := Asymptotics.isLittleO_iff.mp ho (c := c / 2) (by positivity)
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hlower, hupper, eventually_ge_atTop 1] with n hn hn' hn0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn'
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    nlinarith only [hn, hn', mul_pos hc (sq_pos_of_pos hnpos)]
  exact (eventually_atTop.mp hfalse).elim fun n hn ↦ hn n le_rfl



/-!
Choose a triple in every edge. Each triple is chosen at most twice, and three
distinct chosen triples on six vertices would give three original edges on
at most `6 + 3 * (r - 3)` vertices.

The three-uniform input is the Ruzsa–Szemerédi theorem. Its proof below uses
the shadow graph and triangle removal, as in the project's Erdős 716 proof.
-/

open Asymptotics Filter Finset SimpleGraph

namespace Erdos1178H2

variable {n r v : ℕ} {H : Finset (Finset (Fin n))}

/-- Three distinct edges covered by a small vertex set give a forbidden configuration. -/
private theorem containsThree {S a b c : Finset (Fin n)}
    (hv : v ≤ n) (hS : S.card ≤ v)
    (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haS : a ⊆ S) (hbS : b ⊆ S) (hcS : c ⊆ S) :
    H.ContainsSubgraph v 3 := by
  obtain ⟨U, hSU, hU⟩ := exists_superset_card_eq hS (by simpa using hv)
  refine ⟨U, hU, two_lt_card.mpr ?_⟩
  exact ⟨a, mem_filter.mpr ⟨ha, haS.trans hSU⟩,
    b, mem_filter.mpr ⟨hb, hbS.trans hSU⟩,
    c, mem_filter.mpr ⟨hc, hcS.trans hSU⟩, hab, hac, hbc⟩

/-- Enlarging each of three subsets by at most `k` vertices adds at most `3 * k`
vertices to any set covering the three subsets. -/
private theorem coverExtensions {α : Type*} [DecidableEq α]
    {S a b c sa sb sc : Finset α} {k : ℕ}
    (ha : sa ⊆ S) (hb : sb ⊆ S) (hc : sc ⊆ S)
    (hka : (a \ sa).card ≤ k) (hkb : (b \ sb).card ≤ k) (hkc : (c \ sc).card ≤ k) :
    ∃ U : Finset α, U.card ≤ S.card + 3 * k ∧ a ⊆ U ∧ b ⊆ U ∧ c ⊆ U := by
  let U := S ∪ (a \ sa) ∪ (b \ sb) ∪ (c \ sc)
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · have h1 := card_union_le S (a \ sa)
    have h2 := card_union_le (S ∪ (a \ sa)) (b \ sb)
    have h3 := card_union_le (S ∪ (a \ sa) ∪ (b \ sb)) (c \ sc)
    dsimp [U]
    omega
  · intro x hx
    by_cases h : x ∈ sa
    · simp [U, ha h]
    · simp [U, hx, h]
  · intro x hx
    by_cases h : x ∈ sb
    · simp [U, hb h]
    · simp [U, hx, h]
  · intro x hx
    by_cases h : x ∈ sc
    · simp [U, hc h]
    · simp [U, hx, h]

private theorem le_configurationExtremalNumber {k w : ℕ}
    (hU : H.IsUniform k) (hfree : ¬ H.ContainsSubgraph w 3) :
    H.card ≤ Hypergraph.configurationExtremalNumber n k w 3 := by
  unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup
  simp only [mem_filter, mem_powerset]
  exact ⟨fun e he ↦ mem_powersetCard.mpr ⟨subset_univ e, hU e he⟩, hfree⟩

private theorem extremal_le_twice_three (hr : 3 ≤ r) (hn : (r - 2) * 3 + 3 ≤ n) :
    Hypergraph.configurationExtremalNumber n r ((r - 2) * 3 + 3) 3 ≤
      2 * Hypergraph.configurationExtremalNumber n 3 6 3 := by
  classical
  unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  simp only [mem_filter] at hH
  obtain ⟨hH, hfree⟩ := hH
  have hU : H.IsUniform r := fun e he ↦
    (mem_powersetCard.mp (mem_powerset.mp hH he)).2
  have hex (e : Finset (Fin n)) (he : e ∈ H) :
      ∃ t ⊆ e, t.card = 3 :=
    exists_subset_card_eq (by rw [hU e he]; exact hr)
  let pick (e : Finset (Fin n)) := if he : e ∈ H then (hex e he).choose else ∅
  have hpick {e : Finset (Fin n)} (he : e ∈ H) : pick e ⊆ e ∧ (pick e).card = 3 := by
    simpa only [pick, dif_pos he] using (hex e he).choose_spec
  have hrest {e : Finset (Fin n)} (he : e ∈ H) : (e \ pick e).card ≤ r - 3 := by
    rw [card_sdiff_of_subset (hpick he).1, hU e he, (hpick he).2]
  have liftThree {S a b c : Finset (Fin n)} (hS : S.card ≤ 6)
      (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hpa : pick a ⊆ S) (hpb : pick b ⊆ S) (hpc : pick c ⊆ S) : False := by
    obtain ⟨U, hUcard, haU, hbU, hcU⟩ :=
      coverExtensions hpa hpb hpc (hrest ha) (hrest hb) (hrest hc)
    exact hfree (containsThree hn (by omega) ha hb hc hab hac hbc haU hbU hcU)
  have hcount : H.card ≤ 2 * (H.image pick).card := by
    apply card_le_mul_card_image
    intro t ht
    have htc : t.card = 3 := by
      obtain ⟨e, he, rfl⟩ := mem_image.mp ht
      exact (hpick he).2
    by_contra! hmany
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp hmany
    obtain ⟨ha, hpa⟩ := mem_filter.mp ha
    obtain ⟨hb, hpb⟩ := mem_filter.mp hb
    obtain ⟨hc, hpc⟩ := mem_filter.mp hc
    exact liftThree (S := t) (by omega) ha hb hc hab hac hbc
      hpa.subset hpb.subset hpc.subset
  apply hcount.trans
  apply Nat.mul_le_mul_left
  change (H.image pick).card ≤ Hypergraph.configurationExtremalNumber n 3 6 3
  apply le_configurationExtremalNumber
  · intro t ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    exact (hpick he).2
  · rintro ⟨S, hS, hmany⟩
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp hmany
    obtain ⟨ha, haS⟩ := mem_filter.mp ha
    obtain ⟨hb, hbS⟩ := mem_filter.mp hb
    obtain ⟨hc, hcS⟩ := mem_filter.mp hc
    obtain ⟨ea, hea, rfl⟩ := mem_image.mp ha
    obtain ⟨eb, heb, rfl⟩ := mem_image.mp hb
    obtain ⟨ec, hec, rfl⟩ := mem_image.mp hc
    exact liftThree hS.le hea heb hec (ne_of_apply_ne pick hab)
      (ne_of_apply_ne pick hac) (ne_of_apply_ne pick hbc) haS hbS hcS

/-- The shadow graph joins vertices whenever they belong to a common hyperedge. -/
private def shadow (H : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ e ∈ H, x ∈ e ∧ y ∈ e
  symm := ⟨fun _ _ ⟨hne, e, he, hx, hy⟩ ↦ ⟨hne.symm, e, he, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- A pair in a triple leaves one vertex outside the pair. -/
private theorem card_sdiff_pair_le {e : Finset (Fin n)} {x y : Fin n}
    (he : e.card = 3) (hne : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) :
    (e \ {x, y}).card ≤ 1 := by
  rw [card_sdiff_of_subset (by simp [insert_subset_iff, hx, hy]), he, card_pair hne]

private theorem shadow_triangles {hG : DecidableRel (shadow H).Adj}
    (hn : 6 ≤ n) (hU : H.IsUniform 3) (hfree : ¬ H.ContainsSubgraph 6 3) :
    (shadow H).cliqueFinset 3 ⊆ H := by
  classical
  intro T hT
  obtain ⟨x, y, z, ⟨hxy, a, ha, hxa, hya⟩, ⟨hxz, b, hb, hxb, hzb⟩,
    ⟨hyz, c, hc, hyc, hzc⟩, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hT)
  let S : Finset (Fin n) := {x, y, z}
  have hS : S.card = 3 := card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have member {e : Finset (Fin n)} (he : e ∈ H)
      (hx : x ∈ e) (hy : y ∈ e) (hz : z ∈ e) : S ∈ H := by
    have hsub : S ⊆ e := by simp [S, insert_subset_iff, hx, hy, hz]
    rwa [eq_of_subset_of_card_le hsub (by rw [hS, hU e he])]
  by_cases hab : a = b
  · subst b
    exact member ha hxa hya hzb
  by_cases hac : a = c
  · subst c
    exact member ha hxa hya hzc
  by_cases hbc : b = c
  · subst c
    exact member hb hxb hyc hzb
  exfalso
  obtain ⟨U, hcard, haU, hbU, hcU⟩ := coverExtensions (S := S)
    (by simp [S] : ({x, y} : Finset (Fin n)) ⊆ S)
    (by simp [S] : ({x, z} : Finset (Fin n)) ⊆ S)
    (by simp [S] : ({y, z} : Finset (Fin n)) ⊆ S)
    (card_sdiff_pair_le (hU a ha) hxy hxa hya)
    (card_sdiff_pair_le (hU b hb) hxz hxb hzb)
    (card_sdiff_pair_le (hU c hc) hyz hyc hzc)
  exact hfree (containsThree hn (by omega) ha hb hc hab hac hbc haU hbU hcU)

private theorem pair_degree_le (hn : 6 ≤ n) (hU : H.IsUniform 3)
    (hfree : ¬ H.ContainsSubgraph 6 3) {x y : Fin n} (hne : x ≠ y) :
    (H.filter (fun e ↦ ({x, y} : Finset (Fin n)) ⊆ e)).card ≤ 2 := by
  classical
  by_contra! hmany
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp hmany
  obtain ⟨ha, hpa⟩ := mem_filter.mp ha
  obtain ⟨hb, hpb⟩ := mem_filter.mp hb
  obtain ⟨hc, hpc⟩ := mem_filter.mp hc
  let S : Finset (Fin n) := {x, y}
  have hS : S.card = 2 := card_pair hne
  have hrest {e : Finset (Fin n)} (he : e ∈ H) (hse : S ⊆ e) :
      (e \ S).card ≤ 1 := by rw [card_sdiff_of_subset hse, hU e he, hS]
  obtain ⟨U, hcard, haU, hbU, hcU⟩ :=
    coverExtensions (S := S) (Subset.rfl) (Subset.rfl) (Subset.rfl)
      (hrest ha hpa) (hrest hb hpb) (hrest hc hpc)
  exact hfree (containsThree hn (by omega) ha hb hc hab hac hbc haU hbU hcU)

/-- Every original triple must lose a pair when the shadow graph is made triangle-free. -/
private theorem card_le_twice_removed {G' : SimpleGraph (Fin n)}
    [DecidableRel (shadow H).Adj] [DecidableRel G'.Adj]
    (hn : 6 ≤ n) (hU : H.IsUniform 3) (hfree : ¬ H.ContainsSubgraph 6 3)
    (htriangle : G'.CliqueFree 3) :
    H.card ≤ 2 * ((shadow H).edgeFinset \ G'.edgeFinset).card := by
  classical
  let lost := (shadow H).edgeFinset \ G'.edgeFinset
  have hex (e : Finset (Fin n)) (he : e ∈ H) : ∃ p ∈ lost, p ∈ e.sym2 := by
    have hbad : ¬ (e : Set (Fin n)).Pairwise G'.Adj := fun hp ↦
      htriangle e ⟨hp, hU e he⟩
    simp only [Set.Pairwise, mem_coe, not_forall] at hbad
    obtain ⟨x, hx, y, hy, hxy, hnG'⟩ := hbad
    refine ⟨s(x, y), mem_sdiff.mpr ⟨mem_edgeFinset.mpr ?_, ?_⟩, by simp [hx, hy]⟩
    · exact ⟨hxy, e, he, hx, hy⟩
    · exact fun hp ↦ hnG' (mem_edgeFinset.mp hp)
  let zeroVertex : Fin n := ⟨0, by omega⟩
  let dropPair (e : Finset (Fin n)) : Sym2 (Fin n) :=
    if he : e ∈ H then (hex e he).choose else s(zeroVertex, zeroVertex)
  have hd {e : Finset (Fin n)} (he : e ∈ H) :
      dropPair e ∈ lost ∧ dropPair e ∈ e.sym2 := by
    simpa only [dropPair, dif_pos he] using (hex e he).choose_spec
  apply card_le_mul_card_image_of_maps_to (fun e he ↦ (hd he).1)
  intro p hp
  induction p using Sym2.ind with
  | _ x y =>
    have hAdj : (shadow H).Adj x y := mem_edgeFinset.mp (mem_sdiff.mp hp).1
    have hne : x ≠ y := hAdj.1
    refine le_trans (card_le_card ?_) (pair_degree_le hn hU hfree hne)
    intro e he
    obtain ⟨he, hpe⟩ := mem_filter.mp he
    have hmem := hpe ▸ (hd he).2
    exact mem_filter.mpr ⟨he, by simpa [insert_subset_iff] using hmem⟩

/-- Ruzsa–Szemerédi for the Finset extremal number used by the target. -/
private theorem three_uniform :
    (fun n ↦ (Hypergraph.configurationExtremalNumber n 3 6 3 : ℝ)) =o[atTop]
      (fun n ↦ (n : ℝ) ^ 2) := by
  classical
  rw [isLittleO_iff]
  intro ε hε
  let δ := triangleRemovalBound (ε / 2)
  have hδ : 0 < δ := triangleRemovalBound_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop (max 6 N)] with n hn
  have hn₆ : 6 ≤ n := (le_max_left _ _).trans hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 6 N).trans hn
  have hnδ : 1 < δ * n := by
    have h := (div_lt_iff₀ hδ).mp (hN.trans_le hnN)
    simpa only [mul_comm] using h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Hypergraph.configurationExtremalNumber, Hypergraph.extremalNumber]
  refine (Nat.cast_le.mpr (Finset.sup_le fun H hH ↦ Nat.le_floor ?_)).trans
    (Nat.floor_le (by positivity))
  simp only [mem_filter, mem_powerset] at hH
  obtain ⟨hH, hfree⟩ := hH
  have hU : H.IsUniform 3 := fun e he ↦ (mem_powersetCard.mp (hH he)).2
  let G := shadow H
  have hbound : H.card ≤ n ^ 2 := by
    have h := card_le_twice_removed hn₆ hU hfree (cliqueFree_bot (by decide))
    have hchoose : G.edgeFinset.card ≤ n.choose 2 := by
      simpa using G.card_edgeFinset_le_card_choose_two
    have hnchoose : 2 * n.choose 2 ≤ n ^ 2 := by
      rw [mul_comm, Nat.choose_two_right, sq]
      exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact h.trans ((Nat.mul_le_mul_left 2 ((card_le_card (sdiff_subset)).trans hchoose)).trans hnchoose)
  have htri : ((G.cliqueFinset 3).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (card_le_card (shadow_triangles hn₆ hU hfree)).trans hbound
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall : ((G.cliqueFinset 3).card : ℝ) < δ * (n : ℝ) ^ 3 := by
    calc
      _ ≤ (n : ℝ) ^ 2 := htri
      _ < (δ * n) * (n : ℝ) ^ 2 := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hnδ (pow_pos hnpos 2)
      _ = _ := by ring
  obtain ⟨G', hle, _, hremoved, hfree'⟩ := G.triangle_removal (ε := ε / 2)
    (by simpa only [Fintype.card_fin] using hsmall)
  have hcount := card_le_twice_removed hn₆ hU hfree hfree'
  change H.card ≤ 2 * (G.edgeFinset \ G'.edgeFinset).card at hcount
  rw [card_sdiff_of_subset (edgeFinset_mono hle)] at hcount
  have hreal : (H.card : ℝ) ≤ 2 * ((G.edgeFinset.card : ℝ) - G'.edgeFinset.card) := by
    rw [← Nat.cast_sub (card_le_card (edgeFinset_mono hle))]
    exact_mod_cast hcount
  simp only [Fintype.card_fin, Nat.cast_pow] at hremoved
  linarith

end Erdos1178H2

private theorem estimate2 :
    ∀ r : ℕ, 3 ≤ r →
    (fun n ↦ (Hypergraph.configurationExtremalNumber n r ((r - 2) * 3 + 3) 3 : ℝ))
      =o[atTop] (fun n ↦ (n : ℝ) ^ 2) := by
  intro r hr
  rw [isLittleO_iff]
  intro ε hε
  have h3 := (isLittleO_iff.mp Erdos1178H2.three_uniform) (c := ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop ((r - 2) * 3 + 3), h3] with n hn hsmall
  have hbound : (Hypergraph.configurationExtremalNumber n r ((r - 2) * 3 + 3) 3 : ℝ) ≤
      2 * (Hypergraph.configurationExtremalNumber n 3 6 3 : ℝ) := by
    exact_mod_cast Erdos1178H2.extremal_le_twice_three hr hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hsmall ⊢
  linarith

theorem OMA.solution : OMA.R_Erdos1178_erdos_1178_R2.H1 := by
  intro r hr
  let t := (r - 2) * 3 + 3
  change (⨅ (v : ℕ) (_ : (fun n ↦ (Hypergraph.configurationExtremalNumber n r v 3 : ℝ))
      =o[atTop] (fun n ↦ (n : ℝ) ^ 2)), (v : ℕ∞)) = (t : ℕ∞)
  apply le_antisymm
  · exact iInf₂_le (f := fun (v : ℕ) (_ : (fun n ↦ (Hypergraph.configurationExtremalNumber n r v 3 : ℝ))
        =o[atTop] (fun n ↦ (n : ℝ) ^ 2)) => (v : ℕ∞)) t (estimate2 r hr)
  · refine le_iInf₂ fun v hv => ?_
    have ht : t ≤ v := by
      by_contra! h
      exact estimate1 r 3 hr (by decide) v (by dsimp [t] at h; omega) hv
    exact_mod_cast ht
