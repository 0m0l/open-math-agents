import OMAStatements.S_arxiv_1909_09870
namespace OMA.R_arxiv_1909_09870_R1
open OMA.S_arxiv_1909_09870 Finset

/-- The integral circulation criterion for a cubic orientation, with the
usual conversion of a nowhere-zero four-flow to an edge colouring. -/
def H1 : Prop :=
  ∀ (v e : ℕ) (s t : Fin e → Fin v),
    (∀ i, s i ≠ t i) →
    (∀ x, #{i | s i = x} + #{i | t i = x} = 3) →
    (∀ S : Finset (Fin v), #{i | s i ∈ S ∧ t i ∉ S} ≤ 3 * #{i | t i ∈ S ∧ s i ∉ S}) →
    threeEdgeColourable s t

/-- Exceptional orientations. All small shores satisfy the factor-three
cut inequalities, except for cuts of ONE fixed odd size, with a prescribed
split of the crossing edges. No real weights occur here. -/
def H2 : Prop :=
  ∀ (k v e : ℕ) (s t : Fin e → Fin v), 0 < k →
    (v = 8*k+6 ∨ v = 8*k+8) →
    (∀ i, s i ≠ t i) →
    (∀ x, #{i | s i = x} + #{i | t i = x} = 3) →
    (∀ S : Finset (Fin v), S.card ≤ 4*k+4 →
      let a := #{i | s i ∈ S ∧ t i ∉ S}
      let b := #{i | t i ∈ S ∧ s i ∉ S}
      (a ≤ 3*b ∧ b ≤ 3*a) ∨ (S.card = 4*k+3 ∧
        ((a = 3*k+4 ∧ b = k+1) ∨ (b = 3*k+4 ∧ a = k+1)))) →
    threeEdgeColourable s t

section
variable {v e k : ℕ} (s t : Fin e → Fin v)

theorem volume (cub : ∀ x, #{i | s i = x} + #{i | t i = x} = 3)
    (S : Finset (Fin v)) :
    #{i | s i ∈ S ∧ t i ∉ S} + #{i | t i ∈ S ∧ s i ∉ S} +
    2 * #{i | s i ∈ S ∧ t i ∈ S} = 3 * S.card := by
  have h := sum_const_nat (s := S) (f := fun x => #{i | s i = x} + #{i | t i = x})
    (m := 3) (fun x _ => cub x)
  rw [Nat.mul_comm S.card] at h
  rw [← h]
  simp only [← show ∀ (p : Fin e → Prop) [DecidablePred p], (∑ i, if p i then 1 else 0 : ℕ) = #{i | p i} from fun p _ => by simp [sum_boole]]
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro i _
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq]
  by_cases a : s i ∈ S <;> by_cases b : t i ∈ S <;> simp [a,b]

theorem cut_balance (f : Fin e → ℝ)
    (flow : ∀ x, (∑ i, if s i = x then f i else 0) = ∑ i, if t i = x then f i else 0)
    (S : Finset (Fin v)) :
    (∑ i, if s i ∈ S ∧ t i ∉ S then f i else 0) =
      ∑ i, if t i ∈ S ∧ s i ∉ S then f i else 0 := by
  have h := sum_congr (s₁ := S) rfl (fun x _ => flow x)
  rw [sum_comm,sum_comm (s := S)] at h
  simp only [sum_ite_eq] at h
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ (sub_eq_zero.mpr h)
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : s i ∈ S <;> by_cases b : t i ∈ S <;> simp [a,b]

theorem deficit (hk : 0 < k) {r : ℝ} (hr : r < 4 + 1 / (k : ℝ))
    (f : Fin e → ℝ) (bound : ∀ i, 1 ≤ f i ∧ f i ≤ r - 1)
    (flow : ∀ x, (∑ i, if s i = x then f i else 0) = ∑ i, if t i = x then f i else 0)
    (S : Finset (Fin v))
    (bad : 3 * #{i | t i ∈ S ∧ s i ∉ S} < #{i | s i ∈ S ∧ t i ∉ S}) :
    let a := #{i | s i ∈ S ∧ t i ∉ S}
    let b := #{i | t i ∈ S ∧ s i ∉ S}
    k + 1 ≤ b ∧ (b = k+1 → a ≤ 3*b+1) := by
  let A := univ.filter (fun i => s i ∈ S ∧ t i ∉ S)
  let B := univ.filter (fun i => t i ∈ S ∧ s i ∉ S)
  have he : (∑ i ∈ A, f i) = ∑ i ∈ B, f i := by
    unfold A B
    rw [sum_filter,sum_filter]
    exact cut_balance s t f flow S
  have l : (A.card : ℝ) ≤ ∑ i ∈ A, f i := by
    simpa using sum_le_sum (s := A) (fun i _ => (bound i).1)
  have u : (∑ i ∈ B, f i) ≤ (B.card : ℝ) * (r-1) := by
    simpa [mul_sub] using sum_le_sum (s := B) (fun i _ => (bound i).2)
  have gap : 3 * (B.card : ℝ) + 1 ≤ A.card := by exact_mod_cast Nat.succ_le_of_lt bad
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have g : (1 : ℝ) ≤ (B.card : ℝ) * (r-4) := by linarith
  have pos : 0 < r-4 := by
    by_contra! z
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) B.card) z]
  have z : r-4 < 1 / (k : ℝ) := by linarith
  have z' := (lt_div_iff₀ kp).mp z
  change k + 1 ≤ B.card ∧ (B.card = k+1 → A.card ≤ 3*B.card+1)
  constructor
  · by_contra! h
    have sm : (B.card : ℝ) ≤ k := by exact_mod_cast (show B.card ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right sm pos.le]
  · intro hb
    by_contra! h
    have gap' : 3 * (B.card : ℝ) + 1 + 1 ≤ A.card := by exact_mod_cast Nat.succ_le_of_lt h
    have sm : (B.card : ℝ) ≤ 2*k := by exact_mod_cast (show B.card ≤ 2*k by omega)
    linarith [mul_le_mul_of_nonneg_right sm pos.le]

theorem split_count {X Y S : Finset (Fin v)} (un : X ∪ Y = S) (dj : Disjoint X Y)
    (sep : ∀ i, ¬ (s i ∈ X ∧ t i ∈ Y) ∧ ¬ (s i ∈ Y ∧ t i ∈ X)) :
    #{i | s i ∈ S ∧ t i ∉ S} =
      #{i | s i ∈ X ∧ t i ∉ X} + #{i | s i ∈ Y ∧ t i ∉ Y} := by
  subst S
  simp only [← show ∀ (p : Fin e → Prop) [DecidablePred p], (∑ i, if p i then 1 else 0 : ℕ) = #{i | p i} from fun p _ => by simp [sum_boole]]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hx : s i ∈ X → s i ∉ Y := fun h => disjoint_left.mp dj h
  have he := sep i
  simp only [mem_union]
  split_ifs <;> first | rfl | tauto

/-- Either there are at least |S|-1 internal edges or the set splits
into two nonempty parts with no edge across. Grow a tree one edge at a time. -/
theorem grow (S : Finset (Fin v)) (hn : S.Nonempty)
    (few : #{i | s i ∈ S ∧ t i ∈ S} + 1 < S.card) :
    ∃ X Y : Finset (Fin v), X ∪ Y = S ∧ Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
      ∀ i, ¬ (s i ∈ X ∧ t i ∈ Y) ∧ ¬ (s i ∈ Y ∧ t i ∈ X) := by
  let I := fun X : Finset (Fin v) => univ.filter (fun i => s i ∈ X ∧ t i ∈ X)
  let F := S.powerset.filter (fun X => X.Nonempty ∧ X.card ≤ (I X).card + 1)
  have fn : F.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
      singleton_nonempty _,by simp⟩⟩
  obtain ⟨X,hx,hm⟩ := exists_max_image F card fn
  obtain ⟨hu,hx1,hx2⟩ := mem_filter.mp hx
  have xs := mem_powerset.mp hu
  have ys : (S \ X).Nonempty := by
    by_contra h
    have eq : X = S := Subset.antisymm xs (fun x xx => by
      by_contra z
      exact h ⟨x,mem_sdiff.mpr ⟨xx,z⟩⟩)
    rw [eq] at hx2
    exact (not_lt.mpr hx2) few
  have no (x : Fin v) (hx : x ∈ S \ X) (i : Fin e)
      (hi : i ∈ I (insert x X)) (ho : i ∉ I X) : False := by
    obtain ⟨hxs,hxn⟩ := mem_sdiff.mp hx
    have sub : I X ⊂ I (insert x X) := by
      refine ⟨?_,fun h => ho (h hi)⟩
      intro j hj
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨h1,mem_insert_of_mem h2,mem_insert_of_mem h3⟩
    have hlt := card_lt_card sub
    have hi' : insert x X ∈ F := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hxs xs),insert_nonempty _ _,by
        rw [card_insert_of_notMem hxn]
        omega⟩
    have hc := hm _ hi'
    rw [card_insert_of_notMem hxn] at hc
    omega
  refine ⟨X,S \ X,union_sdiff_of_subset xs,disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a),hx1,ys,fun i => ⟨?_,?_⟩⟩
  · rintro ⟨a,b⟩
    exact no _ b i (mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem a,mem_insert_self ..⟩)
      (fun z => (mem_sdiff.mp b).2 (mem_filter.mp z).2.2)
  · rintro ⟨a,b⟩
    exact no _ a i (mem_filter.mpr ⟨mem_univ _,mem_insert_self ..,mem_insert_of_mem b⟩)
      (fun z => (mem_sdiff.mp a).2 (mem_filter.mp z).2.1)

set_option maxHeartbeats 800000 in
theorem rigid
    (cub : ∀ x, #{i | s i = x} + #{i | t i = x} = 3)
    (gap : ∀ S : Finset (Fin v), 3 * #{i | t i ∈ S ∧ s i ∉ S} < #{i | s i ∈ S ∧ t i ∉ S} →
      let a := #{i | s i ∈ S ∧ t i ∉ S}
      let b := #{i | t i ∈ S ∧ s i ∉ S}
      k + 1 ≤ b ∧ (b = k+1 → a ≤ 3*b+1))
    (S : Finset (Fin v)) (sm : S.card ≤ 4*k+4)
    (bad : 3 * #{i | t i ∈ S ∧ s i ∉ S} < #{i | s i ∈ S ∧ t i ∉ S}) :
    S.card = 4*k+3 ∧ #{i | s i ∈ S ∧ t i ∉ S} = 3*k+4 ∧
      #{i | t i ∈ S ∧ s i ∉ S} = k+1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have vol := volume s t cub S
    obtain ⟨hb,ha⟩ := gap S bad
    by_cases few : #{i | s i ∈ S ∧ t i ∈ S} + 1 < S.card
    · have ne : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨X,Y,un,dj,xn,yn,sep⟩ := grow s t S ne few
      have a := split_count s t un dj sep
      have b := split_count t s un dj (fun i =>
        ⟨fun h => (sep i).2 h.symm,fun h => (sep i).1 h.symm⟩)
      have sz := card_union_of_disjoint dj
      rw [un] at sz
      have xp := card_pos.mpr xn
      have yp := card_pos.mpr yn
      have xs : X ⊂ S := ⟨un ▸ subset_union_left,fun h => by have := card_le_card h; omega⟩
      have ys : Y ⊂ S := ⟨un ▸ subset_union_right,fun h => by have := card_le_card h; omega⟩
      have ix := ih X xs (by omega)
      have iy := ih Y ys (by omega)
      have vx := volume s t cub X
      have vy := volume s t cub Y
      by_cases bx : 3 * #{i | t i ∈ X ∧ s i ∉ X} < #{i | s i ∈ X ∧ t i ∉ X}
      · obtain ⟨_,_,_⟩ := ix bx
        by_cases by' : 3 * #{i | t i ∈ Y ∧ s i ∉ Y} < #{i | s i ∈ Y ∧ t i ∉ Y}
        · have := (iy by').1
          omega
        · omega
      · obtain ⟨_,_,_⟩ := iy (by omega)
        omega
    · have eq : #{i | t i ∈ S ∧ s i ∉ S} = k+1 := by omega
      have := ha eq
      omega

theorem positive_case (h₁ : H1) (h₂ : H2)
    (hk : 0 < k) (hv : v ≤ 8*k+8)
    (loop : ∀ i, s i ≠ t i)
    (cub : ∀ x, #{i | s i = x} + #{i | t i = x} = 3)
    {r : ℝ} (hr : r < 4 + 1 / (k : ℝ))
    (f : Fin e → ℝ) (bound : ∀ i, 1 ≤ f i ∧ f i ≤ r - 1)
    (flow : ∀ x, (∑ i, if s i = x then f i else 0) = ∑ i, if t i = x then f i else 0) :
    threeEdgeColourable s t := by
  have left := rigid s t cub (deficit s t hk hr f bound flow)
  have right := rigid t s (fun x => (Nat.add_comm ..).trans (cub x))
    (deficit t s hk hr f bound (fun x => (flow x).symm))
  by_cases order : v = 8*k+6 ∨ v = 8*k+8
  · apply h₂ k v e s t hk order loop cub
    intro S sm
    dsimp only
    by_cases h : 3 * #{i | t i ∈ S ∧ s i ∉ S} < #{i | s i ∈ S ∧ t i ∉ S}
    · obtain ⟨a,b,c⟩ := left S sm h
      exact Or.inr ⟨a,Or.inl ⟨b,c⟩⟩
    by_cases g : 3 * #{i | s i ∈ S ∧ t i ∉ S} < #{i | t i ∈ S ∧ s i ∉ S}
    · obtain ⟨a,b,c⟩ := right S sm g
      exact Or.inr ⟨a,Or.inr ⟨b,c⟩⟩
    exact Or.inl ⟨le_of_not_gt h,le_of_not_gt g⟩
  have even := volume s t cub univ
  simp at even
  have small : v ≤ 8*k+4 := by omega
  apply h₁ v e s t loop cub
  intro S
  by_contra! h
  have cs := card_add_card_compl S
  rw [Fintype.card_fin] at cs
  by_cases sm : S.card ≤ 4*k+2
  · have := (left S (by omega) h).1
    omega
  · have h' : 3 * #{i | s i ∈ Sᶜ ∧ t i ∉ Sᶜ} < #{i | t i ∈ Sᶜ ∧ s i ∉ Sᶜ} := by
      simpa only [mem_compl,not_not,and_comm] using h
    have := (right Sᶜ (by omega) h').1
    omega
end

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1909_09870.main := by
  intro h₁ h₂ k v e s t hk _ hv loop cub _ _ nc r hf
  obtain ⟨_,f,bound,flow⟩ := hf
  by_contra! hr
  let a := fun i => if 0 ≤ f i then s i else t i
  let b := fun i => if 0 ≤ f i then t i else s i
  have nl : ∀ i, a i ≠ b i := by
    intro i
    dsimp only [a,b]
    split <;> first | exact loop i | exact (loop i).symm
  have deg : ∀ x, #{i | a i = x} + #{i | b i = x} = 3 := by
    intro x
    rw [← cub x]
    simp only [← show ∀ (p : Fin e → Prop) [DecidablePred p], (∑ i, if p i then 1 else 0 : ℕ) = #{i | p i} from fun p _ => by simp [sum_boole]]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [a,b]
    by_cases h : 0 ≤ f i <;> simp [h,add_comm]
  have bal : ∀ x, (∑ i, if a i = x then |f i| else 0) = ∑ i, if b i = x then |f i| else 0 := by
    intro x
    apply sub_eq_zero.mp
    refine Eq.trans ?_ (sub_eq_zero.mpr (flow x))
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : 0 ≤ f i
    · simp [a,b,h,abs_of_nonneg h]
    · simp only [a,b,if_neg h,abs_of_neg (not_le.mp h)]
      split_ifs <;> ring
  obtain ⟨c,hc⟩ := positive_case a b h₁ h₂ hk hv nl deg hr (fun i => |f i|) bound bal
  have inc : ∀ x i, incident s t x i → incident a b x i := by
    intro x i h
    by_cases z : 0 ≤ f i <;> simpa [incident,a,b,z,or_comm] using h
  exact nc ⟨c,fun x i j ne hi hj => hc x i j ne (inc x i hi) (inc x j hj)⟩
end OMA.R_arxiv_1909_09870_R1
