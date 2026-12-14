import OMAStatements.S_mo_265125

namespace OMA.S_mo_265125

private def posJump (n : ℕ) (i : Fin (n / 2)) : ZMod (n + 1) :=
  ((i.val + 1 : ℕ) : ZMod (n + 1))

private def antipode (n : ℕ) : ZMod (n + 1) :=
  (((n + 1) / 2 : ℕ) : ZMod (n + 1))

private lemma posJump_val (n : ℕ) (i : Fin (n / 2)) :
    (posJump n i).val = i.val + 1 :=
  ZMod.val_natCast_of_lt (by omega)

private lemma neg_posJump_eq (n : ℕ) (i : Fin (n / 2)) :
    - posJump n i = ((n - i.val : ℕ) : ZMod (n + 1)) := by
  rw [eq_comm, eq_neg_iff_add_eq_zero, posJump]
  norm_cast
  have h : n - i.val + (i.val + 1) = n + 1 := by omega
  rw [h, ZMod.natCast_self]

private lemma neg_posJump_val (n : ℕ) (i : Fin (n / 2)) :
    (- posJump n i).val = n - i.val := by
  rw [neg_posJump_eq]
  exact ZMod.val_natCast_of_lt (by omega)

private lemma antipode_val (n : ℕ) :
    (antipode n).val = (n + 1) / 2 :=
  ZMod.val_natCast_of_lt (by omega)

private lemma neg_antipode (n : ℕ) (hn : n % 2 = 1) :
    - antipode n = antipode n := by
  rw [eq_comm, eq_neg_iff_add_eq_zero, antipode]
  norm_cast
  have h : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by omega
  rw [h, ZMod.natCast_self]

private lemma posJump_injective (n : ℕ) : Function.Injective (posJump n) := by
  intro i j h
  have hv := congrArg ZMod.val h
  rw [posJump_val, posJump_val] at hv
  exact Fin.ext (by omega)

private lemma neg_posJump_injective (n : ℕ) : Function.Injective (fun i => - posJump n i) :=
  neg_injective.comp (posJump_injective n)

private def jumpSet (n r : ℕ) (A : Finset (Fin (n / 2))) : Finset (ZMod (n + 1)) :=
  (A.image (posJump n)) ∪ (A.image (fun i => - posJump n i)) ∪
    (if r % 2 = 1 then {antipode n} else ∅)

private lemma zero_not_mem_jumpSet (n r : ℕ) (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    (A : Finset (Fin (n / 2))) : (0 : ZMod (n + 1)) ∉ jumpSet n r A := by
  simp only [jumpSet, Finset.mem_union, Finset.mem_image, not_or]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, -, hi⟩
    have hv := congrArg ZMod.val hi
    rw [posJump_val, ZMod.val_zero] at hv
    omega
  · rintro ⟨i, -, hi⟩
    have hv := congrArg ZMod.val hi
    rw [neg_posJump_val, ZMod.val_zero] at hv
    omega
  · split_ifs with hr
    · simp only [Finset.mem_singleton]
      intro h0
      have hv := congrArg ZMod.val h0
      rw [antipode_val, ZMod.val_zero] at hv
      omega
    · simp

private lemma neg_mem_jumpSet (n r : ℕ) (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    (A : Finset (Fin (n / 2))) {x : ZMod (n + 1)} (hx : x ∈ jumpSet n r A) :
    -x ∈ jumpSet n r A := by
  simp only [jumpSet, Finset.mem_union, Finset.mem_image] at hx ⊢
  rcases hx with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | h3
  · left; right; exact ⟨i, hi, rfl⟩
  · left; left; exact ⟨i, hi, (neg_neg _).symm⟩
  · right
    split_ifs at h3 ⊢ with hr
    · simp only [Finset.mem_singleton] at h3 ⊢
      subst h3
      exact neg_antipode n (by omega)
    · simp at h3

private lemma card_jumpSet (n r : ℕ) (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    (A : Finset (Fin (n / 2))) (hA : A.card = r / 2) :
    (jumpSet n r A).card = r := by
  have hdisj1 : Disjoint (A.image (posJump n)) (A.image (fun i => - posJump n i)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, -, hj⟩
    have hv := congrArg ZMod.val hj
    rw [neg_posJump_val, posJump_val] at hv
    omega
  have hdisj2 : Disjoint ((A.image (posJump n)) ∪ (A.image (fun i => - posJump n i)))
      (if r % 2 = 1 then {antipode n} else ∅) := by
    split_ifs with hr
    · rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_union, Finset.mem_image, not_or]
      constructor
      · rintro ⟨i, -, hi⟩
        have hv := congrArg ZMod.val hi
        rw [posJump_val, antipode_val] at hv
        omega
      · rintro ⟨i, -, hi⟩
        have hv := congrArg ZMod.val hi
        rw [neg_posJump_val, antipode_val] at hv
        omega
    · exact Finset.disjoint_empty_right _
  unfold jumpSet
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    Finset.card_image_of_injective _ (posJump_injective n),
    Finset.card_image_of_injective _ (neg_posJump_injective n), hA]
  split_ifs with hr <;> simp <;> omega

private lemma posJump_mem_jumpSet_iff (n r : ℕ) (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    (A : Finset (Fin (n / 2))) (i : Fin (n / 2)) :
    posJump n i ∈ jumpSet n r A ↔ i ∈ A := by
  constructor
  · intro h
    simp only [jumpSet, Finset.mem_union, Finset.mem_image] at h
    rcases h with (⟨j, hj, hij⟩ | ⟨j, -, hij⟩) | h3
    · exact (posJump_injective n hij) ▸ hj
    · have hv := congrArg ZMod.val hij
      rw [neg_posJump_val, posJump_val] at hv
      omega
    · split_ifs at h3 with hr
      · simp only [Finset.mem_singleton] at h3
        have hv := congrArg ZMod.val h3
        rw [posJump_val, antipode_val] at hv
        omega
      · simp at h3
  · intro hi
    simp only [jumpSet, Finset.mem_union, Finset.mem_image]
    left; left; exact ⟨i, hi, rfl⟩

private def cayleyGraph (n r : ℕ) (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    (A : Finset (Fin (n / 2))) : SimpleGraph (ZMod (n + 1)) where
  Adj u v := v - u ∈ jumpSet n r A
  symm := ⟨fun u v h => by
    have hneg := neg_mem_jumpSet n r hpar A h
    rwa [neg_sub] at hneg⟩
  loopless := ⟨fun u h => by
    rw [sub_self] at h
    exact zero_not_mem_jumpSet n r hpar A h⟩

private lemma cayleyGraph_neighborSet_ncard (n r : ℕ) (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    (A : Finset (Fin (n / 2))) (hA : A.card = r / 2) (v : ZMod (n + 1)) :
    ((cayleyGraph n r hpar A).neighborSet v).ncard = r := by
  have hset : (cayleyGraph n r hpar A).neighborSet v =
      (fun d : ZMod (n + 1) => v + d) '' (jumpSet n r A : Set (ZMod (n + 1))) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, cayleyGraph, Set.mem_image, Finset.mem_coe]
    constructor
    · intro h
      exact ⟨w - v, h, add_sub_cancel v w⟩
    · rintro ⟨d, hd, rfl⟩
      simpa [add_sub_cancel_left] using hd
  rw [hset, Set.ncard_image_of_injective _ (add_right_injective v), Set.ncard_coe_finset]
  exact card_jumpSet n r hpar A hA

private lemma w_main : ∀ n r : ℕ,
    (if r % 2 = 1 ∧ n % 2 = 0 then 0 else (n / 2).choose (r / 2)) ≤
      Nat.card (RegularGraphs n r) := by
  intro n r
  split_ifs with hpar
  · exact Nat.zero_le _
  · let Dom := {A : Finset (Fin (n / 2)) // A ∈ (Finset.univ : Finset (Fin (n / 2))).powersetCard (r / 2)}
    let f : Dom → RegularGraphs n r := fun A =>
      ⟨cayleyGraph n r hpar A.1,
        cayleyGraph_neighborSet_ncard n r hpar A.1 (Finset.mem_powersetCard.mp A.2).2⟩
    have hf : Function.Injective f := by
      intro A B hAB
      apply Subtype.ext
      ext i
      have hG : cayleyGraph n r hpar A.1 = cayleyGraph n r hpar B.1 := congrArg Subtype.val hAB
      have hadj : (cayleyGraph n r hpar A.1).Adj 0 (posJump n i) ↔
          (cayleyGraph n r hpar B.1).Adj 0 (posJump n i) := by rw [hG]
      simp only [cayleyGraph, sub_zero] at hadj
      rwa [posJump_mem_jumpSet_iff n r hpar A.1 i,
        posJump_mem_jumpSet_iff n r hpar B.1 i] at hadj
    have hcard_dom : Nat.card Dom = (n / 2).choose (r / 2) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
    have hfin : Finite (RegularGraphs n r) := by
      have : Finite (SimpleGraph (ZMod (n + 1))) :=
        Finite.of_injective (fun G : SimpleGraph (ZMod (n + 1)) => G.Adj)
          (fun _ _ h => SimpleGraph.ext h)
      exact Subtype.finite
    rw [← hcard_dom]
    exact Nat.card_le_card_of_injective f hf

end OMA.S_mo_265125

theorem OMA.solution : type_of% @OMA.S_mo_265125.main := OMA.S_mo_265125.w_main
