import OMAReductions.R_opg_big_line_or_big_clique_in_planar_point_sets_R1

namespace OMA.R_opg_big_line_or_big_clique_in_planar_point_sets_R1_H2_R1

open OMA.S_opg_big_line_or_big_clique_in_planar_point_sets

private abbrev P := ℝ × ℝ

private def mono (S : Finset P) (m : ℕ) (R : P → P → Prop) : Prop :=
  ∃ T ⊆ S, m ≤ T.card ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → R x y

private lemma extendMono {S : Finset P} {m : ℕ} {R : P → P → Prop}
    (sym : ∀ x y, R x y → R y x) {x : P} (hx : x ∈ S)
    [DecidablePred (R x)] (h : mono ((S.erase x).filter (R x)) m R) :
    mono S (m+1) R := by
  obtain ⟨T,ht,hm,hr⟩ := h
  have sub := ht.trans (Finset.filter_subset _ _)
  have hn : x ∉ T := fun e => Finset.notMem_erase x S (sub e)
  refine ⟨insert x T, Finset.insert_subset hx (sub.trans (Finset.erase_subset _ _)),
    by rw [Finset.card_insert_of_notMem hn]; omega, ?_⟩
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with rfl | huT <;>
    rcases Finset.mem_insert.mp hv with rfl | hv
  · exact (huv rfl).elim
  · exact (Finset.mem_filter.mp (ht hv)).2
  · exact sym _ _ (Finset.mem_filter.mp (ht huT)).2
  · exact hr u huT v hv huv

private lemma twoColors (a b : ℕ) :
    ∃ n : ℕ, ∀ (S : Finset P), n ≤ S.card → ∀ R : P → P → Prop,
      (∀ x y, R x y → R y x) → mono S a R ∨ mono S b (fun x y => ¬ R x y) := by
  classical
  induction a generalizing b with
  | zero => exact ⟨0, fun _ _ _ _ => .inl ⟨∅, by simp⟩⟩
  | succ a ia =>
    induction b with
    | zero => exact ⟨0, fun _ _ _ _ => .inr ⟨∅, by simp⟩⟩
    | succ b ib =>
      obtain ⟨p,hp⟩ := ia (b+1)
      obtain ⟨q,hq⟩ := ib
      refine ⟨p+q+1, ?_⟩
      intro S hs R sym
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      let A := S.erase x
      have sub : A ⊆ S := Finset.erase_subset _ _
      by_cases h : p ≤ (A.filter (R x)).card
      · rcases hp _ h R sym with u | ⟨T,ht,hb,hr⟩
        · exact .inl (extendMono sym hx u)
        · exact .inr ⟨T,ht.trans ((Finset.filter_subset _ _).trans sub),hb,hr⟩
      · have hc := Finset.card_filter_add_card_filter_not (s := A) (R x)
        have he : A.card = S.card - 1 := Finset.card_erase_of_mem hx
        have hq' : q ≤ (A.filter fun y => ¬ R x y).card := by omega
        rcases hq _ hq' R sym with ⟨T,ht,ha,hr⟩ | u
        · exact .inl ⟨T,ht.trans ((Finset.filter_subset _ _).trans sub),ha,hr⟩
        · exact .inr (extendMono (R := fun u v => ¬ R u v)
            (fun u v h₁ h₂ => h₁ (sym v u h₂)) hx u)

private lemma manyColors (m r : ℕ) :
    ∃ n : ℕ, ∀ (S : Finset P), n ≤ S.card → ∀ c : P → P → ℕ,
      (∀ x y, c x y = c y x) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≤ r) →
      ∃ j, mono S m (fun x y => c x y = j) := by
  induction r with
  | zero =>
    refine ⟨m, fun S hs c _ hc => ⟨0,S,Finset.Subset.refl _,hs,?_⟩⟩
    exact fun x hx y hy h => Nat.eq_zero_of_le_zero (hc x hx y hy h)
  | succ r ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨n,hn⟩ := twoColors m b
    refine ⟨n, ?_⟩
    intro S hs c sym hc
    rcases hn S hs (fun x y => c x y = r+1) (fun x y h => (sym y x).trans h) with
      h | ⟨T,ht,htb,hne⟩
    · exact ⟨r+1,h⟩
    obtain ⟨j,U,hu,hum,hj⟩ := hb T htb c sym (by
      intro x hx y hy h
      have := hc x (ht hx) y (ht hy) h
      have := hne x hx y hy h
      omega)
    exact ⟨j,U,hu.trans ht,hum,hj⟩

open Classical

private lemma onLine (S : Finset P) (x y : P) :
    Collinear ℝ ((S.filter fun z => z ∈ openSegment ℝ x y) : Set P) := by
  classical
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨x,y-x,?_⟩
  intro z hz
  obtain ⟨a,b,_,_,hab,rfl⟩ := (Finset.mem_filter.mp hz).2
  refine ⟨b, ?_⟩
  rw [show a = 1-b by linarith, vadd_eq_add, sub_smul, one_smul, smul_sub]
  abel

/-- A large configuration with exactly one ambient blocker per pair. -/
def H1 : Prop :=
  ∀ k ℓ : ℕ, 6 ≤ k → 4 ≤ ℓ → ∃ m : ℕ, ∀ S T : Finset (ℝ × ℝ),
    T ⊆ S → m ≤ T.card →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ((S.filter fun z => z ∈ openSegment ℝ x y)).card = 1) →
  (∃ L ⊆ S, ℓ ≤ L.card ∧ Collinear ℝ (L : Set (ℝ × ℝ))) ∨
  (∃ K ⊆ S, k ≤ K.card ∧ ∀ v ∈ K, ∀ w ∈ K, v ≠ w → Visible S v w)

/-- Uniform multiple blocking, with the same multiplicity on all pairs. -/
def H2 : Prop :=
  ∀ k ℓ : ℕ, 6 ≤ k → 4 ≤ ℓ → ∃ m : ℕ, ∀ S T : Finset (ℝ × ℝ),
    T ⊆ S → m ≤ T.card → ∀ j : ℕ, 2 ≤ j →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ((S.filter fun z => z ∈ openSegment ℝ x y)).card = j) →
  (∃ L ⊆ S, ℓ ≤ L.card ∧ Collinear ℝ (L : Set (ℝ × ℝ))) ∨
  (∃ K ⊆ S, k ≤ K.card ∧ ∀ v ∈ K, ∀ w ∈ K, v ≠ w → Visible S v w)

theorem main : H1 → H2 → OMA.R_opg_big_line_or_big_clique_in_planar_point_sets_R1.H2 := by
  classical
  intro one many k ℓ hk hl
  obtain ⟨a,ha⟩ := one k ℓ hk hl
  obtain ⟨b,hb⟩ := many k ℓ hk hl
  obtain ⟨n,hn⟩ := manyColors (a+b+k) ℓ
  refine ⟨n, ?_⟩
  intro S hs
  by_cases h : ∃ L ⊆ S, ℓ ≤ L.card ∧ Collinear ℝ (L : Set P)
  · exact .inl h
  have bound (x y : P) : ((S.filter fun z => z ∈ openSegment ℝ x y)).card ≤ ℓ := by
    by_contra! e
    exact h ⟨(S.filter fun z => z ∈ openSegment ℝ x y),Finset.filter_subset _ _,e.le,onLine S x y⟩
  obtain ⟨j,T,ht,hm,hj⟩ := hn S hs (fun x y => ((S.filter fun z => z ∈ openSegment ℝ x y)).card)
    (by intro x y; simp only [openSegment_symm ℝ x y])
    (fun x _ y _ _ => bound x y)
  rcases j with _ | _ | j
  · refine .inr ⟨T,ht,by omega,?_⟩
    intro x hx y hy hxy z hz hseg
    have hz' : z ∈ (S.filter fun z => z ∈ openSegment ℝ x y) := Finset.mem_filter.mpr ⟨hz,hseg⟩
    rw [Finset.card_eq_zero.mp (hj x hx y hy hxy)] at hz'
    exact Finset.notMem_empty _ hz'
  · exact ha S T ht (by omega) hj
  · exact hb S T ht (by omega) (j+2) (by omega) hj

end OMA.R_opg_big_line_or_big_clique_in_planar_point_sets_R1_H2_R1
