import OMAReductions.R_oeis_a095689_R2
import Mathlib

-- Reduction oeis-a095689.R2.H2.R1 of the lower displacement tail
-- Credit: @TexanJimBo
-- An inversion is blocked by an earlier arithmetic progression. A decreasing
-- blocker is itself an inversion with an earlier, disjoint index interval.
-- The resulting injection controls total inversion length by the number
-- with only increasing blockers. High multiplicities have a uniform tail.

namespace OMA.R_oeis_a095689_R2_H2_R1

open Finset OMA.S_oeis_a095689

-- Private lemmas of the parent reduction by @parton69, with the
-- admissibility and greedy predicates expanded at their uses.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a095689.R2.lean#L170-L175 (via LTS Wiki)
private theorem termsAppend {n : ℕ} (hn : 0 < n) :
    terms (n+1)=terms n ++ [sInf (({t : ℕ | 0 < t ∧ t ∉ terms ((n+1)-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < (n+1) →
    (t:ℤ)-( (terms ((n+1)-1)).getD ((n+1)-1-i) 0 : ℤ) ≠
      ((terms ((n+1)-1)).getD ((n+1)-1-i) 0 : ℤ) - ((terms ((n+1)-1)).getD ((n+1)-1-2*i) 0 : ℤ)} : Set ℕ))] := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [terms,Nat.add_sub_cancel]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a095689.R2.lean#L177-L186 (via LTS Wiki)
private theorem termsLength (n : ℕ) : (terms n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : 0 < n
    · rw [termsAppend hn]
      simp [ih]
    · have : n=0 := by omega
      subst n
      rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a095689.R2.lean#L188-L192 (via LTS Wiki)
private theorem valueEq {n : ℕ} (hn : 2 ≤ n) : A094870 n=sInf (({t : ℕ | 0 < t ∧ t ∉ terms (n-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
    (t:ℤ)-( (terms (n-1)).getD (n-1-i) 0 : ℤ) ≠
      ((terms (n-1)).getD (n-1-i) 0 : ℤ) - ((terms (n-1)).getD (n-1-2*i) 0 : ℤ)} : Set ℕ)) := by
  have ht : terms n=terms (n-1)++[sInf (({t : ℕ | 0 < t ∧ t ∉ terms (n-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
    (t:ℤ)-( (terms (n-1)).getD (n-1-i) 0 : ℤ) ≠
      ((terms (n-1)).getD (n-1-i) 0 : ℤ) - ((terms (n-1)).getD (n-1-2*i) 0 : ℤ)} : Set ℕ))] := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using termsAppend (n:=n-1) (by omega)
  rw [A094870,ht]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a095689.R2.lean#L194-L212 (via LTS Wiki)
private theorem termsEntry {n : ℕ} (i : ℕ) (hi : i < n) : (terms n).getD i 0=A094870 (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 0 < n
    · by_cases h : i < n
      · rw [termsAppend hn,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa [termsLength]),
          ← List.getD_eq_getElem?_getD]
        exact ih h
      · have : i=n := by omega
        subst i
        rw [termsAppend hn,List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp [termsLength]),
          termsLength,Nat.sub_self]
        simpa using (valueEq (n:=n+1) (by omega)).symm
    · have hn : n=0 := by omega
      subst n
      have hi' : i=0 := by omega
      subst i
      rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a095689.R2.lean#L214-L220 (via LTS Wiki)
private theorem termMem {n : ℕ} {j : ℕ} (hj : j ∈ Icc 1 n) : A094870 j ∈ terms n := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hi : j-1 < n := by omega
  have hv := termsEntry (n:=n) (j-1) hi
  rw [Nat.sub_add_cancel h₁,List.getD_eq_getElem (terms n) 0 (by simpa [termsLength] using hi)] at hv
  rw [← hv]
  exact List.getElem_mem _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a095689.R2.lean#L222-L227 (via LTS Wiki)
private theorem termMemRev {n t : ℕ} (ht : t ∈ terms n) : ∃ j ∈ Icc 1 n, A094870 j=t := by
  obtain ⟨i,hi,hval⟩ := List.mem_iff_getElem.mp ht
  rw [termsLength] at hi
  refine ⟨i+1,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [← termsEntry i hi,List.getD_eq_getElem (terms n) 0 (by simpa [termsLength] using hi)]
  exact hval

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a095689.R2.lean#L229-L249 (via LTS Wiki)
private theorem allowedNonempty (n : ℕ) : (({t : ℕ | 0 < t ∧ t ∉ terms (n-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
    (t:ℤ)-( (terms (n-1)).getD (n-1-i) 0 : ℤ) ≠
      ((terms (n-1)).getD (n-1-i) 0 : ℤ) - ((terms (n-1)).getD (n-1-2*i) 0 : ℤ)} : Set ℕ)).Nonempty := by
  classical
  let l := terms (n-1)
  let m := l.toFinset.sup id
  have hMax (j : ℕ) : l.getD j 0 ≤ m := by
    rw [List.getD_eq_getElem?_getD]
    cases h : l[j]? with
    | none => simp
    | some x =>
      have hx : x ∈ l.toFinset := List.mem_toFinset.mpr (List.mem_of_getElem? h)
      exact (Finset.le_sup (f:=id) hx : x ≤ m)
  refine ⟨2*m+1,by omega,?_,?_⟩
  · intro hin
    have hm : 2*m+1 ≤ m := Finset.le_sup (f:=id) (List.mem_toFinset.mpr hin)
    omega
  · intro i _ _ eq
    have hM : (l.getD (n-1-i) 0:ℤ) ≤ m := by exact_mod_cast hMax (n-1-i)
    have hL : (0:ℤ) ≤ l.getD (n-1-2*i) 0 := by positivity
    change ((2*m+1:ℕ):ℤ)-(l.getD (n-1-i) 0:ℤ)=
      (l.getD (n-1-i) 0:ℤ)-(l.getD (n-1-2*i) 0:ℤ) at eq
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a095689.R2.lean#L251-L253 (via LTS Wiki)
private theorem valueAllowed {n : ℕ} (hn : 2 ≤ n) : A094870 n ∈ ({t : ℕ | 0 < t ∧ t ∉ terms (n-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
    (t:ℤ)-( (terms (n-1)).getD (n-1-i) 0 : ℤ) ≠
      ((terms (n-1)).getD (n-1-i) 0 : ℤ) - ((terms (n-1)).getD (n-1-2*i) 0 : ℤ)} : Set ℕ) := by
  rw [valueEq hn]
  exact Nat.sInf_mem (allowedNonempty n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a095689.R2.lean#L255-L260 (via LTS Wiki)
private theorem positiveValue {n : ℕ} (hn : 0 < n) : 0 < A094870 n := by
  by_cases h : 2 ≤ n
  · exact (valueAllowed h).1
  · have : n=1 := by omega
    subst n
    decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a095689.R2.lean#L262-L276 (via LTS Wiki)
private theorem greedyInjective : Function.Injective A094870 := by
  intro i j he
  suffices h : ∀ i j, i < j → A094870 i ≠ A094870 j by
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (h i j hij he).elim
    · exact hij
    · exact (h j i hji he.symm).elim
  intro p q hpq heq
  by_cases hp : p=0
  · subst p
    have hz : A094870 0=0 := rfl
    have hpos := positiveValue (by omega : 0 < q)
    omega
  · have hnomem := (valueAllowed (by omega : 2 ≤ q)).2.1
    exact hnomem (heq ▸ termMem (mem_Icc.mpr ⟨by omega,by omega⟩))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a095689.R2.lean#L278-L303 (via LTS Wiki)
private theorem actualGreedy : ∀ n t : ℕ, 0 < n → 0 < t → t < A094870 n →
    (∃ j ∈ Icc 1 (n-1), A094870 j=t) ∨
      ∃ i : ℕ, 0 < i ∧ 2*i < n ∧ 2*A094870 (n-i)=t+A094870 (n-2*i) := by
  intro n t hn ht hlt
  have h₂ : 2 ≤ n := by
    by_contra hn'
    have he : n=1 := by omega
    have hb : A094870 1=1 := rfl
    rw [he,hb] at hlt
    omega
  by_cases hused : t ∈ terms (n-1)
  · exact Or.inl (termMemRev hused)
  · right
    have hnA : t ∉ ({t : ℕ | 0 < t ∧ t ∉ terms (n-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
    (t:ℤ)-( (terms (n-1)).getD (n-1-i) 0 : ℤ) ≠
      ((terms (n-1)).getD (n-1-i) 0 : ℤ) - ((terms (n-1)).getD (n-1-2*i) 0 : ℤ)} : Set ℕ) := by
      intro h
      have he := Nat.sInf_le h
      rw [← valueEq h₂] at he
      omega
    have hx : ¬∀ i : ℕ, 1 ≤ i → 2*i < n →
        (t:ℤ)-((terms (n-1)).getD (n-1-i) 0:ℤ) ≠
         ((terms (n-1)).getD (n-1-i) 0:ℤ)-((terms (n-1)).getD (n-1-2*i) 0:ℤ) :=
      fun h => hnA ⟨ht,hused,h⟩
    push Not at hx
    obtain ⟨i,hi,hni,hEq⟩ := hx
    rw [termsEntry (n:=n-1) (n-1-i) (by omega),
      termsEntry (n:=n-1) (n-1-2*i) (by omega),
      show n-1-i+1=n-i by omega,show n-1-2*i+1=n-2*i by omega] at hEq
    exact ⟨i,by omega,hni,by omega⟩


lemma inversion_blocked {j i : ℕ} (hj : 0 < j) (h : j < i) (hv : A094870 i < A094870 j) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k < j ∧ 2*A094870 (j-k)=A094870 i + A094870 (j-2*k) := by
  rcases actualGreedy j (A094870 i) hj (positiveValue (by omega)) hv with hbad | hblock
  · obtain ⟨p,hp,he⟩ := hbad
    have hpi := greedyInjective he
    have := (mem_Icc.mp hp).2
    omega
  · exact hblock

/-- A disjoint earlier interval for each nonterminal pair pays for its length.
The injection may have arbitrarily long chains. -/
lemma length_budget (N : ℕ) (I R : Finset (ℕ × ℕ)) (hr : R ⊆ I)
    (hi : ∀ z ∈ I, z.1 < z.2 ∧ z.2 ≤ N)
    (f : ℕ × ℕ → ℕ × ℕ) (hf : ∀ z ∈ I \ R, f z ∈ I ∧ (f z).2 ≤ z.1)
    (hinj : Set.InjOn f ↑(I \ R)) :
    (∑ z ∈ I, (z.2 - z.1)) ≤ N * R.card := by
  have part : (∑ z ∈ I \ R, (N - z.1)) ≤ ∑ z ∈ I, (N - z.2) := by
    calc
      _ ≤ ∑ z ∈ I \ R, (N - (f z).2) :=
        sum_le_sum fun z hz => Nat.sub_le_sub_left (hf z hz).2 _
      _ = ∑ y ∈ (I \ R).image f, (N-y.2) :=
        (sum_image (f := fun y : ℕ × ℕ => N-y.2) hinj).symm
      _ ≤ _ := sum_le_sum_of_subset (image_subset_iff.mpr fun z hz => (hf z hz).1)
  have term : (∑ z ∈ R, (N - z.1)) ≤ N * R.card := by
    calc
      _ ≤ ∑ _z ∈ R, N := sum_le_sum fun _ _ => Nat.sub_le _ _
      _ = _ := by simp [mul_comm]
  have budget : (∑ z ∈ I, (N-z.2)) + (∑ z ∈ I, (z.2-z.1)) =
      (∑ z ∈ I \ R, (N-z.1)) + ∑ z ∈ R, (N-z.1) := by
    rw [← sum_add_distrib, sum_sdiff hr]
    apply sum_congr rfl
    intro z hz
    have := hi z hz
    omega
  omega

/-- Every badly delayed value forces at least s distinct inversions of
length at least s ending there. -/
lemma delay_cost (b : ℕ → ℕ) (hpos : ∀ i : ℕ, 0 < i → 0 < b i) (hi : Function.Injective b)
    (N h s : ℕ) (hs : 2*s ≤ h)
    (I : Finset (ℕ × ℕ))
    (hI : ∀ i j, 1 ≤ j → j < i → i ≤ N → b i < b j → (j,i) ∈ I) :
    ((Icc 1 N).filter fun i => b i + h < i).card * (s*s) ≤ ∑ z ∈ I, (z.2-z.1) := by
  let D := (Icc 1 N).filter fun i => b i + h < i
  let A := fun i => (Icc 1 (i-s-1)).filter fun j => b i < b j
  have many (i : ℕ) (hiD : i ∈ D) : s ≤ (A i).card := by
    let T := Icc 1 (i-s-1)
    have hb : (T \ A i).card ≤ b i := by
      have hsub : Set.MapsTo b ↑(T \ A i) ↑(Icc 1 (b i)) := by
        intro j hj
        obtain ⟨hjt,hja⟩ := mem_sdiff.mp hj
        have hj1 := (mem_Icc.mp hjt).1
        exact mem_Icc.mpr ⟨hpos j hj1,le_of_not_gt fun e => hja (mem_filter.mpr ⟨hjt,e⟩)⟩
      simpa using card_le_card_of_injOn b hsub hi.injOn
    have split := card_sdiff_add_card_eq_card (show A i ⊆ T from filter_subset _ _)
    have tt : T.card = i-s-1 := by simp [T]
    have hdelay := (mem_filter.mp hiD).2
    omega
  let P := D.sigma (fun i => A i)
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun z => (z.2,z.1)
  have hfi : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  have edge (z : Σ _ : ℕ, ℕ) (hz : z ∈ P) : f z ∈ I ∧ s ≤ (f z).2 - (f z).1 := by
    obtain ⟨hiD,hjA⟩ := mem_sigma.mp hz
    have hin := (mem_Icc.mp (mem_filter.mp hiD).1).2
    obtain ⟨hj,hb⟩ := mem_filter.mp hjA
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    exact ⟨hI _ _ hj1 (by omega) hin hb, by dsimp [f]; omega⟩
  have pc : D.card*s ≤ P.card := by
    dsimp only [P]
    rw [card_sigma]
    simpa using (sum_le_sum many : (∑ _i ∈ D, s) ≤ ∑ i ∈ D, (A i).card)
  change D.card*(s*s) ≤ _
  calc
    _ = D.card*s*s := by rw [mul_assoc]
    _ ≤ P.card*s := Nat.mul_le_mul_right _ pc
    _ = ∑ _z ∈ P, s := by simp
    _ ≤ ∑ z ∈ P, ((f z).2-(f z).1) := sum_le_sum fun z hz => (edge z hz).2
    _ = ∑ z ∈ P.image f, (z.2-z.1) :=
      (sum_image (f := fun z : ℕ × ℕ => z.2-z.1) hfi.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset (image_subset_iff.mpr fun z hz => (edge z hz).1)

/-- A bound for each fixed positive multiplicity suffices. The witness
budget controls the tail uniformly. -/
lemma sum_levels (R : ℕ → Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℕ)
    (hp : ∀ N, ∀ z ∈ R N, 0 < w z)
    (ht : ∀ N, (∑ z ∈ R N, w z) ≤ N*N)
    (hl : ∀ m : ℕ, 0 < m → ∀ L : ℕ, 0 < L → ∃ M : ℕ, ∀ N ≥ M,
      L * ((R N).filter fun z => w z = m).card ≤ N*N) :
    ∀ L : ℕ, 0 < L → ∃ M : ℕ, ∀ N ≥ M, L * (R N).card ≤ N*N := by
  have low (a : ℕ) : ∀ L : ℕ, 0 < L → ∃ M : ℕ, ∀ N ≥ M,
      L * ((R N).filter fun z => w z ≤ a).card ≤ N*N := by
    induction a with
    | zero =>
      intro L hL
      refine ⟨0, fun N _ => ?_⟩
      have e : ((R N).filter fun z => w z ≤ 0) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro z hz
        exact not_le.mpr (hp N z hz)
      rw [e]
      simp
    | succ a ih =>
      intro L hL
      obtain ⟨M,hm⟩ := ih (2*L) (by omega)
      obtain ⟨J,hj⟩ := hl (a+1) (by omega) (2*L) (by omega)
      refine ⟨max M J, fun N hn => ?_⟩
      let U := (R N).filter fun z => w z ≤ a
      let V := (R N).filter fun z => w z = a+1
      have hsub : ((R N).filter fun z => w z ≤ a+1) ⊆ U ∪ V := by
        intro z hz
        obtain ⟨hz,hwa⟩ := mem_filter.mp hz
        rcases lt_or_eq_of_le hwa with h|h
        · exact mem_union_left _ (mem_filter.mpr ⟨hz,by omega⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
      have h := Nat.mul_le_mul_left L ((card_le_card hsub).trans (card_union_le U V))
      rw [mul_add] at h
      have hu : 2*L*U.card ≤ N*N := hm N (by omega)
      have hv : 2*L*V.card ≤ N*N := hj N (by omega)
      rw [mul_assoc] at hu hv
      omega
  intro L hL
  obtain ⟨M,hm⟩ := low (2*L) (2*L) (by omega)
  refine ⟨M, fun N hn => ?_⟩
  let U := (R N).filter fun z => w z ≤ 2*L
  let V := R N \ U
  have hu : 2*L*U.card ≤ N*N := hm N hn
  have hsub : V ⊆ R N := sdiff_subset
  have hv : 2*L*V.card ≤ N*N := by
    calc
      _ = ∑ _z ∈ V, 2*L := by simp [mul_comm]
      _ ≤ ∑ z ∈ V, w z := by
        apply sum_le_sum
        intro z hz
        obtain ⟨hz,hu⟩ := mem_sdiff.mp hz
        exact le_of_not_ge fun h => hu (mem_filter.mpr ⟨hz,h⟩)
      _ ≤ ∑ z ∈ R N, w z := sum_le_sum_of_subset hsub
      _ ≤ _ := ht N
  have he : V.card + U.card = (R N).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [← he, mul_add]
  rw [mul_assoc] at hu hv
  omega

/-- At most one blocked later index for each pair consisting of a stage j
and a step k. This gives a bound uniform over the number of witnesses. -/
lemma incidence (N : ℕ) (b : ℕ → ℕ) (hi : Function.Injective b)
    (R : Finset (ℕ × ℕ)) (w : ℕ × ℕ → Finset ℕ)
    (hr : ∀ z ∈ R, 1 ≤ z.1 ∧ z.1 ≤ N)
    (hw : ∀ z, ∀ k ∈ w z, 1 ≤ k ∧ 2*k < z.1 ∧ 2*b (z.1-k)=b z.2 + b (z.1-2*k)) :
    (∑ z ∈ R, (w z).card) ≤ N*N := by
  let f : (Σ _ : ℕ × ℕ, ℕ) → ℕ × ℕ := fun u => (u.1.1,u.2)
  have hmap : Set.MapsTo f ↑(R.sigma w) ↑(Icc 1 N ×ˢ Icc 1 N) := by
    intro x hx
    obtain ⟨hz,hk⟩ := mem_sigma.mp hx
    have h := hr _ hz
    obtain ⟨h1,h2,_⟩ := hw _ _ hk
    exact mem_product.mpr ⟨mem_Icc.mpr h,mem_Icc.mpr ⟨h1,show x.2 ≤ N by omega⟩⟩
  have hinj : Set.InjOn f ↑(R.sigma w) := by
    rintro ⟨⟨j,i⟩,k⟩ hx ⟨⟨a,l⟩,t⟩ hy he
    change (j,k) = (a,t) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have h₁ := (hw _ _ (mem_sigma.mp hx).2).2.2
    have h₂ := (hw _ _ (mem_sigma.mp hy).2).2.2
    change 2*b (j-k)=b i + b (j-2*k) at h₁
    change 2*b (j-k)=b l + b (j-2*k) at h₂
    have hil := hi (show b i = b l by omega)
    subst l
    rfl
  have h := card_le_card_of_injOn f hmap hinj
  rw [card_sigma, card_product] at h
  simpa using h

/-- Descending blockers map injectively to earlier inversions. -/
lemma predecessors (b : ℕ → ℕ) (hi : Function.Injective b)
    (I R : Finset (ℕ × ℕ)) (w : ℕ × ℕ → Finset ℕ)
    (hw : ∀ z, ∀ k ∈ w z, 1 ≤ k ∧ 2*k < z.1 ∧ 2*b (z.1-k)=b z.2 + b (z.1-2*k))
    (he : ∀ z ∈ I, ∀ r s, 1 ≤ r → r < s → s < z.1 → b s < b r → (r,s) ∈ I)
    (hr : ∀ z ∈ I, (∀ k ∈ w z, b (z.1-k) < b z.2) → z ∈ R)
    (hz : ∀ z ∈ I, z.1 < z.2) :
    ∃ f : ℕ × ℕ → ℕ × ℕ, (∀ z ∈ I \ R, f z ∈ I ∧ (f z).2 ≤ z.1) ∧
      Set.InjOn f ↑(I \ R) := by
  classical
  have obtainK (z : ℕ × ℕ) : ∃ k, z ∈ I \ R → k ∈ w z ∧ b z.2 < b (z.1-k) := by
    by_cases h : z ∈ I \ R
    · obtain ⟨hI,hR⟩ := mem_sdiff.mp h
      have hn : ¬ (∀ k ∈ w z, b (z.1-k) < b z.2) := fun h => hR (hr z hI h)
      push Not at hn
      obtain ⟨k,hk,hb⟩ := hn
      have hlt := hz z hI
      have hne : b z.2 ≠ b (z.1-k) := fun e => (by have := hi e; omega)
      exact ⟨k,fun _ => ⟨hk,lt_of_le_of_ne hb hne⟩⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose k hk using obtainK
  let f := fun z : ℕ × ℕ => (z.1-2*k z,z.1-k z)
  have info (z : ℕ × ℕ) (h : z ∈ I \ R) :
      f z ∈ I ∧ (f z).2 ≤ z.1 ∧ 2*(f z).2 = z.1 + (f z).1 ∧
      2*b (f z).2 = b z.2 + b (f z).1 := by
    obtain ⟨hwz,hb⟩ := hk z h
    obtain ⟨hk1,hk2,hk3⟩ := hw z _ hwz
    dsimp only [f]
    refine ⟨he z (mem_sdiff.mp h).1 _ _ (by omega) (by omega) (by omega) (by omega),
      by omega,by omega,hk3⟩
  refine ⟨f,fun z h => ⟨(info z h).1,(info z h).2.1⟩,?_⟩
  intro x hx y hy eq
  obtain ⟨ha,hb⟩ := (info x hx).2.2
  obtain ⟨hc,hd⟩ := (info y hy).2.2
  rw [eq] at ha hb
  exact Prod.ext (by omega) (hi (by omega))

lemma arithmetic (N K s D R : ℕ) (hk : 0 < K) (hn : 2*K ≤ N) (hs : s=N/(2*K))
    (hc : D*(s*s) ≤ N*R) (hr : (4*K)^3 * R ≤ N*N) : D ≤ N/K := by
  have hsp : 0 < s := hs.symm ▸ Nat.div_pos hn (by omega)
  have h1 : 2*K*s ≤ N := by rw [hs, mul_comm]; exact Nat.div_mul_le_self _ _
  have h2 : N < (s+1)*(2*K) := by
    rw [hs]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  have h3 : N ≤ 4*K*s := by nlinarith [Nat.mul_le_mul_left K hsp]
  have h4 : (4*K)^3 * (D*(s*s)) ≤ (4*K)^3 * (s*(s*s)) := by
    calc
      _ ≤ (4*K)^3 * (N*R) := Nat.mul_le_mul_left _ hc
      _ = N*((4*K)^3 * R) := by ring
      _ ≤ N*(N*N) := Nat.mul_le_mul_left _ hr
      _ = N^3 := by ring
      _ ≤ (4*K*s)^3 := Nat.pow_le_pow_left h3 _
      _ = _ := by ring
  have h5 : D ≤ s := le_of_mul_le_mul_right (le_of_mul_le_mul_left h4 (by positivity))
    (by positivity)
  exact (Nat.le_div_iff_mul_le hk).mpr (by nlinarith [Nat.mul_le_mul_right K h5])

/-- Single-witness inversions with no descending blocker have zero density. -/
def H1 : Prop :=
  let b := A094870
  let W := fun z : ℕ × ℕ => (Icc 1 ((z.1-1)/2)).filter fun k =>
    2*b (z.1-k) = b z.2 + b (z.1-2*k)
  ∀ L : ℕ, 0 < L → ∃ M : ℕ, ∀ N ≥ M,
    let I := (Icc 1 N ×ˢ Icc 1 N).filter fun z => z.1 < z.2 ∧ b z.2 < b z.1
    let R := I.filter fun z => ∀ k ∈ W z, b (z.1-k) < b z.2
    L * (R.filter fun z => (W z).card = 1).card ≤ N*N

/-- For each fixed multiplicity of at least two, inversions with only
ascending blockers at that multiplicity have zero density. No uniformity
in the multiplicity is needed. -/
def H2 : Prop :=
  let b := A094870
  let W := fun z : ℕ × ℕ => (Icc 1 ((z.1-1)/2)).filter fun k =>
    2*b (z.1-k) = b z.2 + b (z.1-2*k)
  ∀ m : ℕ, 2 ≤ m → ∀ L : ℕ, 0 < L → ∃ M : ℕ, ∀ N ≥ M,
    let I := (Icc 1 N ×ˢ Icc 1 N).filter fun z => z.1 < z.2 ∧ b z.2 < b z.1
    let R := I.filter fun z => ∀ k ∈ W z, b (z.1-k) < b z.2
    L * (R.filter fun z => (W z).card = m).card ≤ N*N

theorem main : H1 → H2 → OMA.R_oeis_a095689_R2.H2 := by
  intro h1 h2 K hK
  let b := A094870
  let W := fun z : ℕ × ℕ => (Icc 1 ((z.1-1)/2)).filter fun k =>
    2*b (z.1-k) = b z.2 + b (z.1-2*k)
  let I := fun N : ℕ => (Icc 1 N ×ˢ Icc 1 N).filter fun z => z.1 < z.2 ∧ b z.2 < b z.1
  let R := fun N : ℕ => (I N).filter fun z => ∀ k ∈ W z, b (z.1-k) < b z.2
  have hw (z) (k) (hk : k ∈ W z) :
      1 ≤ k ∧ 2*k < z.1 ∧ 2*b (z.1-k)=b z.2 + b (z.1-2*k) := by
    obtain ⟨hi,he⟩ := mem_filter.mp hk
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    exact ⟨h₁,by omega,he⟩
  have inv (N) (z) (hz : z ∈ I N) :
      1 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ N ∧ b z.2 < b z.1 := by
    obtain ⟨hu,hle,hlt⟩ := mem_filter.mp hz
    obtain ⟨hj,hi⟩ := mem_product.mp hu
    exact ⟨(mem_Icc.mp hj).1,hle,(mem_Icc.mp hi).2,hlt⟩
  have enough (N) (z) (hz : z ∈ R N) : 0 < (W z).card := by
    obtain ⟨hj,hij,_,hv⟩ := inv N z (mem_filter.mp hz).1
    obtain ⟨k,hk,hl,he⟩ := inversion_blocked hj hij hv
    exact card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,by omega⟩,he⟩⟩
  have cap (N) : (∑ z ∈ R N, (W z).card) ≤ N*N := by
    refine incidence N b greedyInjective (R N) W ?_ hw
    intro z hz
    obtain ⟨h₁,h₂,h₃,_⟩ := inv N z (mem_filter.mp hz).1
    exact ⟨h₁,by omega⟩
  have levels (m : ℕ) (hm : 0 < m) : ∀ L : ℕ, 0 < L → ∃ M : ℕ, ∀ N ≥ M,
      L * ((R N).filter fun z => (W z).card = m).card ≤ N*N := by
    rcases eq_or_ne m 1 with rfl | hne
    · exact h1
    · exact h2 m (by omega)
  obtain ⟨M,hm⟩ := sum_levels R (fun z => (W z).card) enough cap levels
    ((4*K)^3) (by positivity)
  refine ⟨max M (2*K), fun N hN => ?_⟩
  have hin (i j : ℕ) (hj : 1 ≤ j) (hij : j < i) (hi : i ≤ N) (hb : b i < b j) :
      (j,i) ∈ I N := by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hj,by omega⟩,
      mem_Icc.mpr ⟨by omega,hi⟩⟩,hij,hb⟩
  have he (z) (hz : z ∈ I N) (r s) (hr : 1 ≤ r) (hrs : r < s)
      (hs : s < z.1) (hb : b s < b r) : (r,s) ∈ I N := by
    have := inv N z hz
    exact hin s r hr hrs (by omega) hb
  obtain ⟨f,hf,hfi⟩ := predecessors b greedyInjective (I N) (R N) W hw he
    (fun _ hz h => mem_filter.mpr ⟨hz,h⟩) (fun z hz => (inv N z hz).2.1)
  have len := length_budget N (I N) (R N) (filter_subset _ _)
    (fun z hz => ⟨(inv N z hz).2.1,(inv N z hz).2.2.1⟩) f hf hfi
  let s := N/(2*K)
  have hs : 2*s ≤ N/K := by
    apply (Nat.le_div_iff_mul_le hK).mpr
    rw [mul_assoc,mul_comm s,← mul_assoc,mul_comm]
    exact Nat.div_mul_le_self _ _
  have cost := delay_cost b (fun _ h => positiveValue h) greedyInjective N (N/K) s hs (I N) hin
  exact arithmetic N K s _ _ hK (by omega) rfl (cost.trans len) (hm N (by omega))

end OMA.R_oeis_a095689_R2_H2_R1
