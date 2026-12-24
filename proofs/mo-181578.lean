import OMAStatements.S_mo_181578
import Mathlib

open OMA.S_mo_181578

private def mkIneq {n : ℕ} (m p : Mon n) : IntAffineIneq n :=
  (fun j => (m.2 j : ℤ) - (p.2 j : ℤ), p.1 - m.1)

private lemma mkIneq_iff {n : ℕ} (m p : Mon n) (x : Fin n → ℝ) :
    (∑ j, ((mkIneq m p).1 j : ℝ) * x j) ≤ (mkIneq m p).2 ↔
      monEval m x ≤ monEval p x := by
  simp only [mkIneq, Int.cast_sub, Int.cast_natCast, sub_mul,
    Finset.sum_sub_distrib, monEval]
  constructor <;> intro h <;> linarith

private noncomputable def leCell {n : ℕ} (f g : TropPoly n)
    (c : ∀ m : ↥f, ↥g) : List (IntAffineIneq n) :=
  (Finset.univ : Finset ↥f).toList.map (fun m => mkIneq m.1 (c m).1)

private lemma mem_leCell {n : ℕ} (f g : TropPoly n)
    (c : ∀ m : ↥f, ↥g) (x : Fin n → ℝ) :
    polyMem (leCell f g c) x ↔
      ∀ m : ↥f, monEval m.1 x ≤ monEval (c m).1 x := by
  classical
  constructor
  · intro h m
    apply (mkIneq_iff m.1 (c m).1 x).mp
    apply h
    simp [leCell]
  · intro h d hd
    rw [leCell, List.mem_map] at hd
    obtain ⟨m, _hm, rfl⟩ := hd
    exact (mkIneq_iff m.1 (c m).1 x).mpr (h m)

private lemma coe_le_eval {n : ℕ} (g : TropPoly n) (x : Fin n → ℝ) (a : ℝ) :
    (a : WithBot ℝ) ≤ tropEval g x ↔ ∃ p ∈ g, a ≤ monEval p x := by
  classical
  induction g using Finset.induction_on with
  | empty => simp [tropEval]
  | @insert p g hp ih =>
      simp [tropEval, hp, ih, le_max_iff, or_assoc]

private lemma eval_le_iff {n : ℕ} (f g : TropPoly n) (x : Fin n → ℝ) :
    tropEval f x ≤ tropEval g x ↔
      ∀ m ∈ f, ∃ p ∈ g, monEval m x ≤ monEval p x := by
  classical
  constructor
  · intro h m hm
    apply (coe_le_eval g x (monEval m x)).mp
    exact (Finset.le_sup
      (f := fun m : Mon n => (monEval m x : WithBot ℝ)) hm).trans h
  · intro h
    unfold tropEval
    apply Finset.sup_le
    intro m hm
    obtain ⟨p, hp, hmp⟩ := h m hm
    exact (coe_le_eval g x (monEval m x)).mpr ⟨p, hp, hmp⟩

private def Decomp {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (P : ι → List (IntAffineIneq n)),
    ∀ x, x ∈ S ↔ ∃ i, polyMem (P i) x

private lemma decomp_le {n : ℕ} (f g : TropPoly n) :
    Decomp {x | tropEval f x ≤ tropEval g x} := by
  classical
  refine ⟨(∀ m : ↥f, ↥g), inferInstance, leCell f g, ?_⟩
  intro x
  change tropEval f x ≤ tropEval g x ↔
    ∃ c, polyMem (leCell f g c) x
  rw [eval_le_iff]
  constructor
  · intro h
    have h' : ∀ m : ↥f, ∃ p : ↥g, monEval m.1 x ≤ monEval p.1 x := by
      intro m
      obtain ⟨p, hp, hmp⟩ := h m.1 m.2
      exact ⟨⟨p, hp⟩, hmp⟩
    choose c hc using h'
    exact ⟨c, (mem_leCell f g c x).mpr hc⟩
  · rintro ⟨c, hc⟩ m hm
    refine ⟨(c ⟨m, hm⟩).1, (c ⟨m, hm⟩).2, ?_⟩
    exact (mem_leCell f g c x).mp hc ⟨m, hm⟩

private lemma decomp_univ {n : ℕ} :
    Decomp (Set.univ : Set (Fin n → ℝ)) := by
  refine ⟨Unit, inferInstance, fun _ => [], ?_⟩
  intro x
  simp [polyMem]

private lemma decomp_inter {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : Decomp S) (hT : Decomp T) : Decomp (S ∩ T) := by
  classical
  obtain ⟨ι, hι, P, hP⟩ := hS
  obtain ⟨κ, hκ, Q, hQ⟩ := hT
  letI : Finite ι := hι
  letI : Finite κ := hκ
  refine ⟨ι × κ, inferInstance, fun i => P i.1 ++ Q i.2, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := (hP x).mp hx.1
    obtain ⟨k, hk⟩ := (hQ x).mp hx.2
    refine ⟨(i, k), ?_⟩
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hi d hd
    · exact hk d hd
  · rintro ⟨⟨i, k⟩, hik⟩
    have hi : polyMem (P i) x := by
      intro d hd
      exact hik d (List.mem_append_left _ hd)
    have hk : polyMem (Q k) x := by
      intro d hd
      exact hik d (List.mem_append_right _ hd)
    exact ⟨(hP x).mpr ⟨i, hi⟩, (hQ x).mpr ⟨k, hk⟩⟩

private lemma decomp_union {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : Decomp S) (hT : Decomp T) : Decomp (S ∪ T) := by
  classical
  obtain ⟨ι, hι, P, hP⟩ := hS
  obtain ⟨κ, hκ, Q, hQ⟩ := hT
  letI : Finite ι := hι
  letI : Finite κ := hκ
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim P Q, ?_⟩
  intro x
  constructor
  · intro hx
    rcases hx with hx | hx
    · obtain ⟨i, hi⟩ := (hP x).mp hx
      exact ⟨Sum.inl i, hi⟩
    · obtain ⟨k, hk⟩ := (hQ x).mp hx
      exact ⟨Sum.inr k, hk⟩
  · rintro ⟨i, hi⟩
    rcases i with i | k
    · exact Or.inl ((hP x).mpr ⟨i, hi⟩)
    · exact Or.inr ((hQ x).mpr ⟨k, hi⟩)

private lemma decomp_eq {n : ℕ} (f g : TropPoly n) :
    Decomp {x | tropEval f x = tropEval g x} := by
  have hset : {x | tropEval f x = tropEval g x} =
      {x | tropEval f x ≤ tropEval g x} ∩
        {x | tropEval g x ≤ tropEval f x} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨h.le, h.ge⟩
    · rintro ⟨h₁, h₂⟩
      exact le_antisymm h₁ h₂
  rw [hset]
  exact decomp_inter (decomp_le f g) (decomp_le g f)

private lemma decomp_list {n : ℕ} (q : TropRel n → Set (Fin n → ℝ))
    (hq : ∀ r, Decomp (q r)) (l : List (TropRel n)) :
    Decomp {x | ∀ r ∈ l, x ∈ q r} := by
  induction l with
  | nil =>
      have hset : (Set.univ : Set (Fin n → ℝ)) =
          {x | ∀ r ∈ ([] : List (TropRel n)), x ∈ q r} := by
        ext x
        simp
      rw [← hset]
      exact decomp_univ
  | cons r l ih =>
      have hset : q r ∩ {x | ∀ t ∈ l, x ∈ q t} =
          {x | ∀ t ∈ r :: l, x ∈ q t} := by
        ext x
        simp
      rw [← hset]
      exact decomp_inter (hq r) ih

private lemma decomp_semialg {n : ℕ} (s : TropSemialg n) :
    Decomp (semialgSet s) := by
  induction s with
  | basic eqs ineqs =>
      have heqs : Decomp {x | ∀ r ∈ eqs,
          tropEval r.1 x = tropEval r.2 x} :=
        decomp_list (fun r => {x | tropEval r.1 x = tropEval r.2 x})
          (fun r => decomp_eq r.1 r.2) eqs
      have hineqs : Decomp {x | ∀ r ∈ ineqs,
          tropEval r.1 x ≤ tropEval r.2 x} :=
        decomp_list (fun r => {x | tropEval r.1 x ≤ tropEval r.2 x})
          (fun r => decomp_le r.1 r.2) ineqs
      have hset : semialgSet (TropSemialg.basic eqs ineqs) =
          {x | ∀ r ∈ eqs, tropEval r.1 x = tropEval r.2 x} ∩
            {x | ∀ r ∈ ineqs, tropEval r.1 x ≤ tropEval r.2 x} := by
        ext x
        simp [semialgSet]
      rw [hset]
      exact decomp_inter heqs hineqs
  | union s t hs ht =>
      exact decomp_union hs ht

theorem OMA.solution : type_of% @OMA.S_mo_181578.main := by
  intro n s
  obtain ⟨ι, hfin, P, hP⟩ := decomp_semialg s
  refine ⟨ι, hfin, P, hP, ?_⟩
  intro f
  have hnonpos : ∀ x, tropEval f x ≤ 0 ↔
      ∀ m ∈ f, monEval m x ≤ 0 := by
    intro x
    constructor
    · intro h m hm
      have hle : (monEval m x : WithBot ℝ) ≤ tropEval f x := by
        exact Finset.le_sup
          (f := fun m : Mon n => (monEval m x : WithBot ℝ)) hm
      have hz : (monEval m x : WithBot ℝ) ≤ (0 : WithBot ℝ) := hle.trans h
      have hz' : (monEval m x : WithBot ℝ) ≤ ((0 : ℝ) : WithBot ℝ) := by
        simpa using hz
      exact WithBot.coe_le_coe.mp hz'
    · intro h
      unfold tropEval
      apply Finset.sup_le
      intro m hm
      have hm' : (monEval m x : WithBot ℝ) ≤ ((0 : ℝ) : WithBot ℝ) :=
        WithBot.coe_le_coe.mpr (h m hm)
      simpa using hm'
  constructor
  · intro h i
    rintro ⟨x, hx, hall⟩
    have hxS : x ∈ semialgSet s := (hP x).mpr ⟨i, hx⟩
    have hgt := h x hxS
    have hle : tropEval f x ≤ 0 := (hnonpos x).mpr hall
    exact (not_lt_of_ge hle) hgt
  · intro h x hxS
    obtain ⟨i, hi⟩ := (hP x).mp hxS
    have hn : ¬ ∀ m ∈ f, monEval m x ≤ 0 := by
      intro hall
      exact h i ⟨x, hi, hall⟩
    have hnotle : ¬ tropEval f x ≤ 0 := by
      intro hle
      exact hn ((hnonpos x).mp hle)
    exact (not_le).mp hnotle
