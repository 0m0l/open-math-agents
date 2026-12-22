import OMAStatements.S_oeis_a095689

/-!
# Rising obstructions for the greedy permutation
Credit: @mariebks

A skipped cell (t,v) records a smaller unused positive v at time t. When a
blocking pair p,q descends in value, (p,f(q)) is another skipped cell.
Over a prefix, these links are injective. Summing the drops in time leaves
only the cells with exclusively rising blockers to count. The upper side
suffices because each set of missing labels forces a triangle of upper
skips. We separate the remaining skips by the sign of the displacement
at the middle position of a blocker.

Source: https://oeis.org/A095689
The prefix facts and outlier transfer through limitFromOutliers below are
adapted from @parton69 with definitions expanded for this reduction.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a095689.R2.lean
Credit to @gblacher2 for the statement, P. Hegarty for the conjecture and
blocker injection, and @kazionovm for the Lean formulation in notes
700405 and 700412.
-/

namespace OMA.R_oeis_a095689_R3

open Finset
open OMA.S_oeis_a095689 (terms A094870 a)

private theorem closeOfNotBad {b : ℕ → ℕ} {N h i : ℕ} (hi : i ∈ Icc 1 N)
    (hn : i ∉ ((Icc 1 N).filter fun i => i+h < b i ∨ b i+h < i)) : b i ≤ i+h ∧ i ≤ b i+h := by
  simpa [hi,not_or,not_lt] using hn

private theorem blockClose {b : ℕ → ℕ} {N h n t i : ℕ} (hn : n ≤ N) (hb : (0 < i ∧ 2*i < n ∧ 2*b (n-i)=t+b (n-2*i)))
    (hM : n-i ∉ ((Icc 1 N).filter fun i => i+h < b i ∨ b i+h < i)) (hL : n-2*i ∉ ((Icc 1 N).filter fun i => i+h < b i ∨ b i+h < i)) : t ∈ Icc (n-3*h) (n+3*h) := by
  obtain ⟨hi,hni,hb⟩ := hb
  obtain ⟨hM₁,hM₂⟩ := closeOfNotBad (mem_Icc.mpr ⟨by omega,by omega⟩) hM
  obtain ⟨hL₁,hL₂⟩ := closeOfNotBad (mem_Icc.mpr ⟨by omega,by omega⟩) hL
  exact mem_Icc.mpr ⟨by omega,by omega⟩

private theorem blockIndexUnique {b : ℕ → ℕ} (hinj : Function.Injective b) {t n i m j : ℕ}
    (hn : (0 < i ∧ 2*i < n ∧ 2*b (n-i)=t+b (n-2*i))) (hm : (0 < j ∧ 2*j < m ∧ 2*b (m-j)=t+b (m-2*j)))
    (h : n-i=m-j ∨ n-2*i=m-2*j) : n=m := by
  obtain ⟨_,hn₀,hn⟩ := hn
  obtain ⟨_,hm₀,hm⟩ := hm
  rcases h with h | h
  · have he := congrArg b h
    have hl : n-2*i=m-2*j := hinj (by omega)
    omega
  · have he := congrArg b h
    have hm : n-i=m-j := hinj (by omega)
    omega

private theorem upperBound {b : ℕ → ℕ} (hb : (∀ n t : ℕ, 0 < n → 0 < t → t < b n →
      (∃ j ∈ Icc 1 (n-1), b j=t) ∨ ∃ i, (0 < i ∧ 2*i < n ∧ 2*b (n-i)=t+b (n-2*i)))) {n h : ℕ} (hn : 0 < n) :
    b n ≤ n+6*h+1+2*(((Icc 1 n).filter fun i => i+h < b i ∨ b i+h < i)).card := by
  classical
  let U := (Icc 1 (n-1)).image b
  let P := Icc (n-3*h) (n+3*h)
  let index := Icc 1 ((n-1)/2)
  let left := index.filter fun i => n-2*i ∈ ((Icc 1 n).filter fun i => i+h < b i ∨ b i+h < i)
  let mid := index.filter fun i => n-i ∈ ((Icc 1 n).filter fun i => i+h < b i ∨ b i+h < i)
  let vals := fun i => 2*b (n-i)-b (n-2*i)
  let A := Icc 1 (b n-1)
  have hsub : A ⊆ U ∪ P ∪ left.image vals ∪ mid.image vals := by
    intro t ht
    simp only [A,mem_Icc] at ht
    obtain h | ⟨i,hi⟩ := hb n t hn (by omega) (by omega)
    · obtain ⟨j,hj,rfl⟩ := h
      have hj' : b j ∈ U := mem_image_of_mem b hj
      simp [hj']
    · have hiSet : i ∈ index := by
        obtain ⟨h₀,h₁,_⟩ := hi
        exact mem_Icc.mpr ⟨h₀,by omega⟩
      have hv : vals i=t := by dsimp [vals]; rcases hi with ⟨_,_,he⟩; omega
      by_cases hL : n-2*i ∈ ((Icc 1 n).filter fun i => i+h < b i ∨ b i+h < i)
      · have h : t ∈ left.image vals := hv ▸ mem_image_of_mem vals (mem_filter.mpr ⟨hiSet,hL⟩)
        simp [h]
      by_cases hM : n-i ∈ ((Icc 1 n).filter fun i => i+h < b i ∨ b i+h < i)
      · have h : t ∈ mid.image vals := hv ▸ mem_image_of_mem vals (mem_filter.mpr ⟨hiSet,hM⟩)
        simp [h]
      have hP : t ∈ P := blockClose le_rfl hi hM hL
      simp [hP]
  have hLeft : left.card ≤ (((Icc 1 n).filter fun i => i+h < b i ∨ b i+h < i)).card := by
    apply card_le_card_of_injOn (fun i => n-2*i)
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro i hi j hj eq
      have hi' := (mem_Icc.mp (mem_filter.mp hi).1).2
      have hj' := (mem_Icc.mp (mem_filter.mp hj).1).2
      change n-2*i=n-2*j at eq
      omega
  have hMid : mid.card ≤ (((Icc 1 n).filter fun i => i+h < b i ∨ b i+h < i)).card := by
    apply card_le_card_of_injOn (fun i => n-i)
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro i hi j hj eq
      have hi' := (mem_Icc.mp (mem_filter.mp hi).1).2
      have hj' := (mem_Icc.mp (mem_filter.mp hj).1).2
      change n-i=n-j at eq
      omega
  have hU : U.card ≤ n-1 := by
    exact card_image_le.trans_eq (by simp [Nat.card_Icc])
  have hP : P.card ≤ 6*h+1 := by simp [P,Nat.card_Icc]; omega
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h' := card_union_le (U ∪ P) (left.image vals)
  have h'' := card_union_le U P
  have hlv := card_image_le (s:=left) (f:=vals)
  have hmv := card_image_le (s:=mid) (f:=vals)
  simp only [A,Nat.card_Icc] at h
  omega

private theorem missingBound {b : ℕ → ℕ} (hb : (∀ n t : ℕ, 0 < n → 0 < t → t < b n →
      (∃ j ∈ Icc 1 (n-1), b j=t) ∨ ∃ i, (0 < i ∧ 2*i < n ∧ 2*b (n-i)=t+b (n-2*i)))) (hinj : Function.Injective b)
    {N h t : ℕ} (ht : 0 < t) (missing : ∀ j ∈ Icc 1 N, b j ≠ t) :
    N ≤ t+3*h+3*(((Icc 1 N).filter fun i => i+h < b i ∨ b i+h < i)).card := by
  classical
  let B := ((Icc 1 N).filter fun i => i+h < b i ∨ b i+h < i)
  let S := Icc (t+3*h+1) N
  let G := S.filter fun n => n ∉ B
  have hIn n (hn : n ∈ G) : t+3*h < n ∧ n ≤ N ∧ n ∉ B := by
    have hh := mem_filter.mp hn
    have h₀ := mem_Icc.mp hh.1
    exact ⟨by omega,h₀.2,hh.2⟩
  have hBlock n (hn : n ∈ G) : ∃ i, (0 < i ∧ 2*i < n ∧ 2*b (n-i)=t+b (n-2*i)) := by
    obtain ⟨hn₀,hnN,hnB⟩ := hIn n hn
    have hClose := closeOfNotBad (mem_Icc.mpr ⟨by omega,hnN⟩) hnB
    rcases hb n t (by omega) ht (by omega) with ⟨j,hj,hjt⟩ | hw
    · have hI := mem_Icc.mp hj
      exact (missing j (mem_Icc.mpr ⟨hI.1,by omega⟩) hjt).elim
    · exact hw
  let w : ℕ → ℕ := fun n => if hn : n ∈ G then Classical.choose (hBlock n hn) else 0
  have hw n (hn : n ∈ G) : 0 < w n ∧ 2*w n < n ∧ 2*b (n-w n) = t+b (n-2*w n) := by
    dsimp only [w]
    rw [dif_pos hn]
    exact Classical.choose_spec (hBlock n hn)
  let L := G.filter fun n => n-2*w n ∈ B
  let M := G.filter fun n => n-w n ∈ B
  have hG : G ⊆ L ∪ M := by
    intro n hn
    have h := hIn n hn
    simp only [L,M,mem_union,mem_filter,hn,true_and]
    by_contra! hbad
    have hnear := mem_Icc.mp (blockClose h.2.1 (hw _ hn) hbad.2 hbad.1)
    omega
  have hL : L.card ≤ B.card := by
    apply card_le_card_of_injOn (fun n => n-2*w n)
    · intro n hn
      exact (mem_filter.mp hn).2
    · intro n hn m hm he
      exact blockIndexUnique hinj (hw n (mem_filter.mp hn).1) (hw m (mem_filter.mp hm).1) (Or.inr he)
  have hM : M.card ≤ B.card := by
    apply card_le_card_of_injOn (fun n => n-w n)
    · intro n hn
      exact (mem_filter.mp hn).2
    · intro n hn m hm he
      exact blockIndexUnique hinj (hw n (mem_filter.mp hn).1) (hw m (mem_filter.mp hm).1) (Or.inl he)
  have hS : S ⊆ G ∪ B := by
    intro n hn
    simp only [G,mem_union,mem_filter,hn,true_and]
    tauto
  have h₁ := (card_le_card hG).trans (card_union_le _ _)
  have h₂ := (card_le_card hS).trans (card_union_le _ _)
  simp only [S,Nat.card_Icc] at h₂
  dsimp [B] at hL hM h₂
  omega

private theorem termsAppend {n : ℕ} (hn : 0 < n) :
    terms (n+1)=terms n ++ [sInf (({t | 0 < t ∧ t ∉ terms ((n+1)-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < (n+1) →
    (t:ℤ)-( (terms ((n+1)-1)).getD ((n+1)-1-i) 0 : ℤ) ≠
      ((terms ((n+1)-1)).getD ((n+1)-1-i) 0 : ℤ) - ((terms ((n+1)-1)).getD ((n+1)-1-2*i) 0 : ℤ)} : Set ℕ))] := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [terms,Nat.add_sub_cancel]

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

private theorem valueEq {n : ℕ} (hn : 2 ≤ n) : A094870 n=sInf (({t | 0 < t ∧ t ∉ terms (n-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
    (t:ℤ)-( (terms (n-1)).getD (n-1-i) 0 : ℤ) ≠
      ((terms (n-1)).getD (n-1-i) 0 : ℤ) - ((terms (n-1)).getD (n-1-2*i) 0 : ℤ)} : Set ℕ)) := by
  have ht : terms n=terms (n-1)++[sInf (({t | 0 < t ∧ t ∉ terms (n-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
    (t:ℤ)-( (terms (n-1)).getD (n-1-i) 0 : ℤ) ≠
      ((terms (n-1)).getD (n-1-i) 0 : ℤ) - ((terms (n-1)).getD (n-1-2*i) 0 : ℤ)} : Set ℕ))] := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using termsAppend (n:=n-1) (by omega)
  rw [A094870,ht]
  simp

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

private theorem termMem {n : ℕ} {j : ℕ} (hj : j ∈ Icc 1 n) : A094870 j ∈ terms n := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hi : j-1 < n := by omega
  have hv := termsEntry (n:=n) (j-1) hi
  rw [Nat.sub_add_cancel h₁,List.getD_eq_getElem (terms n) 0 (by simpa [termsLength] using hi)] at hv
  rw [← hv]
  exact List.getElem_mem _

private theorem termMemRev {n t : ℕ} (ht : t ∈ terms n) : ∃ j ∈ Icc 1 n, A094870 j=t := by
  obtain ⟨i,hi,hval⟩ := List.mem_iff_getElem.mp ht
  rw [termsLength] at hi
  refine ⟨i+1,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [← termsEntry i hi,List.getD_eq_getElem (terms n) 0 (by simpa [termsLength] using hi)]
  exact hval

private theorem allowedNonempty (n : ℕ) : (({t | 0 < t ∧ t ∉ terms (n-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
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

private theorem valueAllowed {n : ℕ} (hn : 2 ≤ n) : A094870 n ∈ ({t | 0 < t ∧ t ∉ terms (n-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
    (t:ℤ)-( (terms (n-1)).getD (n-1-i) 0 : ℤ) ≠
      ((terms (n-1)).getD (n-1-i) 0 : ℤ) - ((terms (n-1)).getD (n-1-2*i) 0 : ℤ)} : Set ℕ) := by
  rw [valueEq hn]
  exact Nat.sInf_mem (allowedNonempty n)

private theorem positiveValue {n : ℕ} (hn : 0 < n) : 0 < A094870 n := by
  by_cases h : 2 ≤ n
  · exact (valueAllowed h).1
  · have : n=1 := by omega
    subst n
    decide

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

private theorem actualGreedy : (∀ n t : ℕ, 0 < n → 0 < t → t < A094870 n →
      (∃ j ∈ Icc 1 (n-1), A094870 j=t) ∨ ∃ i, (0 < i ∧ 2*i < n ∧ 2*A094870 (n-i)=t+A094870 (n-2*i))) := by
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
    have hnA : t ∉ ({t | 0 < t ∧ t ∉ terms (n-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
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

private theorem outlierBound (b : ℕ → ℕ) (N h : ℕ) :
    (((Icc 1 N).filter fun i => i+h < b i ∨ b i+h < i)).card ≤ (((Icc 1 N).filter fun i => i+h < b i)).card+(((Icc 1 N).filter fun i => b i+h < i)).card := by
  have hEq : ((Icc 1 N).filter fun i => i+h < b i ∨ b i+h < i) = ((Icc 1 N).filter fun i => i+h < b i) ∪ ((Icc 1 N).filter fun i => b i+h < i) := by
    ext i
    simp only [mem_filter,mem_union]
    tauto
  rw [hEq]
  exact card_union_le _ _

private theorem limitFromOutliers
    (upper : ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M,
      (((Icc 1 N).filter fun i => i+(N/K) < A094870 i)).card ≤ N/K)
    (lower : ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M,
      (((Icc 1 N).filter fun i => A094870 i+(N/K) < i)).card ≤ N/K) :
    Filter.Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)) Filter.atTop (nhds 1) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (max (20 : ℝ) (80/ε))
  have hK₀ : (20:ℝ) < K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK₁ : (80:ℝ)/ε < K := lt_of_le_of_lt (le_max_right _ _) hK
  have hKn : 20 < K := by exact_mod_cast hK₀
  have hKr : (0:ℝ) < K := by positivity
  have hKpos : 0 < K := by omega
  have hεK : (80:ℝ) < ε*K := by
    have h := (div_lt_iff₀ hε).mp hK₁
    simpa only [mul_comm] using h
  obtain ⟨P,hP⟩ := upper K hKpos
  obtain ⟨Q,hQ⟩ := lower K hKpos
  let M := max P (max Q K)
  have hMP : P ≤ M := le_max_left _ _
  have hMQ : Q ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMK : K ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hCount (N : ℕ) (hN : M ≤ N) : (((Icc 1 N).filter fun i => i+(N/K) < A094870 i ∨ A094870 i+(N/K) < i)).card ≤ 2*(N/K) := by
    have h := outlierBound A094870 N (N/K)
    have h₁ := hP N (hMP.trans hN)
    have h₂ := hQ N (hMQ.trans hN)
    omega
  refine ⟨3*M+2,?_⟩
  intro v hv
  have hvpos : 0 < v := by omega
  have hvK : K ≤ v := by omega
  let z := v/K
  let N := v+20*(z+1)
  have hMN : M ≤ N := by dsimp [N]; omega
  have hzLt : v < K*(z+1) := by
    dsimp [z]
    have h := Nat.lt_mul_div_succ v hKpos
    simpa only [mul_comm,Nat.succ_eq_add_one] using h
  have hNlt : N < (2*(z+1))*K := by
    dsimp [N]
    have hMul := Nat.mul_le_mul_right (z+1) (Nat.le_of_lt hKn)
    nlinarith only [hzLt,hMul]
  have hNdiv : N/K ≤ 2*(z+1) := Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hKpos).mpr hNlt)
  have hex : ∃ j ∈ Icc 1 N, A094870 j=v := by
    by_contra! h
    have hMiss := missingBound actualGreedy greedyInjective (h:=N/K) hvpos h
    have hc := hCount N hMN
    have hBound : N ≤ v+9*(N/K) := by omega
    change v+20*(z+1) ≤ v+9*(N/K) at hBound
    have h9 : 9*(N/K) ≤ 18*(z+1) := by
      have hmul := Nat.mul_le_mul_left 9 hNdiv
      simpa only [← Nat.mul_assoc, show 9*2=18 by decide] using hmul
    have h18 : 18*(z+1) < 20*(z+1) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.succ_pos z)
    exact (Nat.not_lt_of_ge (Nat.le_of_add_le_add_left hBound)) (h9.trans_lt h18)
  have hSet : {k : ℕ | 1 ≤ k ∧ A094870 k=v}.Nonempty := by
    obtain ⟨j,hj,eq⟩ := hex
    exact ⟨j,(mem_Icc.mp hj).1,eq⟩
  have ha : 1 ≤ a v ∧ A094870 (a v)=v := Nat.sInf_mem hSet
  have haN : a v ≤ N := by
    obtain ⟨j,hj,eq⟩ := hex
    exact (Nat.sInf_le (show j ∈ {k : ℕ | 1 ≤ k ∧ A094870 k=v} from ⟨(mem_Icc.mp hj).1,eq⟩)).trans (mem_Icc.mp hj).2
  have hCoarse : ∀ n : ℕ, 0 < n → A094870 n ≤ 3*n+1 := by
    intro n hn
    have hB := upperBound actualGreedy (h:=0) hn
    have hc := card_le_card (filter_subset (fun i => i+0 < A094870 i ∨ A094870 i+0 < i) (Icc 1 n))
    simp only [Nat.card_Icc] at hc
    change (((Icc 1 n).filter fun i => i+0 < A094870 i ∨ A094870 i+0 < i)).card ≤ n+1-1 at hc
    omega
  have hMa : M ≤ a v := by
    have h := hCoarse (a v) (by omega)
    rw [ha.2] at h
    omega
  have hAv : v ≤ a v+11*(a v/K) := by
    have hb := upperBound actualGreedy (h:=a v/K) (by omega : 0 < a v)
    have hc := hCount (a v) hMa
    have ht : 0 < a v/K := (Nat.one_le_div_iff hKpos).mpr (hMK.trans hMa)
    rw [ha.2] at hb
    omega
  have hvR : (0:ℝ) < v := by exact_mod_cast hvpos
  have hInf : (1-ε)*(v:ℝ) < (a v:ℝ) := by
    by_cases h : v ≤ a v
    · have h₀ : (v:ℝ) ≤ a v := by exact_mod_cast h
      nlinarith only [h₀,mul_pos hε hvR]
    · have hh : a v ≤ v := by omega
      have hZ : a v/K ≤ v/K := Nat.div_le_div_right hh
      have hn : v ≤ a v+11*(v/K) := hAv.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 11 hZ) _)
      have hR : (v:ℝ) ≤ (a v:ℝ)+11*((v/K:ℕ):ℝ) := by exact_mod_cast hn
      have hzReal : ((v/K:ℕ):ℝ)*(K:ℝ) ≤ v := by exact_mod_cast Nat.div_mul_le_self v K
      have hc : (11:ℝ) < ε*K := by linarith
      have hV : (11:ℝ)*(v:ℝ) < (ε*K)*(v:ℝ) := mul_lt_mul_of_pos_right hc hvR
      apply (mul_lt_mul_iff_right₀ hKr).mp
      nlinarith only [mul_le_mul_of_nonneg_right hR hKr.le,mul_le_mul_of_nonneg_left hzReal (by norm_num : (0:ℝ) ≤ 11),hV]
  have hSup : (a v:ℝ) < (1+ε)*(v:ℝ) := by
    have haR : (a v:ℝ) ≤ (v:ℝ)+20*((z:ℝ)+1) := by
      dsimp [N] at haN
      exact_mod_cast haN
    have hzReal : (z:ℝ)*(K:ℝ) ≤ v := by exact_mod_cast Nat.div_mul_le_self v K
    have hKv : (K:ℝ) ≤ v := by exact_mod_cast hvK
    have hc : (40:ℝ) < ε*K := by linarith
    have hV : (40:ℝ)*(v:ℝ) < (ε*K)*(v:ℝ) := mul_lt_mul_of_pos_right hc hvR
    apply (mul_lt_mul_iff_right₀ hKr).mp
    nlinarith only [mul_le_mul_of_nonneg_right haR hKr.le,
      mul_le_mul_of_nonneg_left hzReal (by norm_num : (0:ℝ) ≤ 20),
      mul_le_mul_of_nonneg_left hKv (by norm_num : (0:ℝ) ≤ 20),hV]
  rw [Real.dist_eq,abs_lt]
  constructor
  · have h := (lt_div_iff₀ hvR).mpr hInf
    linarith
  · have h := (div_lt_iff₀ hvR).mpr hSup
    linarith


/-- Associate each cell of D with a distinct earlier cell in E.
The sum of the time drops is bounded by the number of cells outside D
times the prefix length, by summing the remaining time N−t. -/
theorem time_drop (N : ℕ) (E D : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ × ℕ)
    (hs : D ⊆ E) (hN : ∀ z ∈ E, z.1 ≤ N)
    (hg : ∀ z ∈ D, g z ∈ E ∧ (g z).1 ≤ z.1) (hinj : Set.InjOn g D) :
    (∑ z ∈ D, (z.1 - (g z).1)) ≤ (E \ D).card * N := by
  let u := fun z : ℕ × ℕ => N-z.1
  have hsub : D.image g ⊆ E := image_subset_iff.mpr (fun z hz => (hg z hz).1)
  have hle : (∑ z ∈ D, u (g z)) ≤ ∑ z ∈ E, u z := by
    rw [← sum_image hinj]
    exact sum_le_sum_of_subset hsub
  have he : (∑ z ∈ D, u (g z)) =
      (∑ z ∈ D, u z) + ∑ z ∈ D, (z.1 - (g z).1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro z hz
    have h1 := hN _ (hs hz)
    have h2 := (hg z hz).2
    unfold u
    omega
  have hrest : (∑ z ∈ E \ D, u z) ≤ (E \ D).card * N := by
    calc
      _ ≤ ∑ _z ∈ E \ D, N := sum_le_sum (fun _ _ => Nat.sub_le _ _)
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [he, ← sum_sdiff hs] at hle
  omega

private theorem small_drops {E D : Finset (ℕ × ℕ)} {N h : ℕ}
    (hh : 0 < h) (hN : h ≤ N) (g : ℕ × ℕ → ℕ × ℕ)
    (hs : D ⊆ E) (hc : ∀ z ∈ E, 1 ≤ z.1 ∧ z.1 ≤ N)
    (hg : ∀ z ∈ D, g z ∈ E ∧ (g z).1 ≤ z.1)
    (hinj : Set.InjOn g D)
    (hshort : (D.filter fun z => z.1 - (g z).1 < h).card ≤ N*h)
    (hf : (E \ D).card ≤ 2*(h*h)) : E.card ≤ 5*N*h := by
  let S := D.filter fun z => z.1 - (g z).1 < h
  let L := D \ S
  have htime := time_drop N E D g hs (fun z hz => (hc z hz).2) hg hinj
  have hlong : L.card*h ≤ N*(2*h)*h := by
    calc
      L.card*h = ∑ _z ∈ L, h := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ z ∈ L, (z.1 - (g z).1) := by
        apply sum_le_sum
        intro z hz
        obtain ⟨hd,hn⟩ := mem_sdiff.mp hz
        exact le_of_not_gt (fun hlt => hn (mem_filter.mpr ⟨hd,hlt⟩))
      _ ≤ ∑ z ∈ D, (z.1 - (g z).1) := sum_le_sum_of_subset sdiff_subset
      _ ≤ (E \ D).card * N := htime
      _ ≤ 2*(h*h)*N := Nat.mul_le_mul_right N hf
      _ = N*(2*h)*h := by ring
  have hl := Nat.le_of_mul_le_mul_right hlong hh
  have hs1 : L.card = D.card - S.card := card_sdiff_of_subset (filter_subset _ _)
  have hs2 := card_sdiff_of_subset hs
  have hmul := Nat.mul_le_mul_right h hN
  change S.card ≤ N*h at hshort
  rw [show N*(2*h)=2*(N*h) by ring] at hl
  rw [show 5*N*h=5*(N*h) by ring]
  omega


/-- Finite transfer from skipped cells with only rising blockers to all upper skips. -/
theorem rising_bound {N h : ℕ} (hh : 0 < h) (hN : h ≤ N)
    (E : Finset (ℕ × ℕ)) (hE : ∀ z, z ∈ E ↔ 1 ≤ z.1 ∧ z.1 ≤ N ∧ 1 ≤ z.2 ∧ z.2 < A094870 z.1 ∧
      (∀ k, 1 ≤ k → k < z.1 → A094870 k ≠ z.2) ∧ z.1 ≤ z.2)
    (hsparse : ∀ C : Finset (ℕ × ℕ), (∀ z ∈ C, 1 ≤ z.1 ∧ z.1 ≤ N ∧ 1 ≤ z.2 ∧ z.2 < A094870 z.1 ∧
      (∀ k, 1 ≤ k → k < z.1 → A094870 k ≠ z.2) ∧ z.1 ≤ z.2 ∧
      ¬ (∃ d : ℕ, 0 < d ∧ 2*d < z.1 ∧
      2*A094870 (z.1-d) = z.2 + A094870 (z.1-2*d) ∧ z.2 < A094870 (z.1-2*d))) → C.card ≤ 2*(h*h)) :
    E.card ≤ 5*N*h := by
  classical
  let down := fun z : ℕ × ℕ => ∃ d : ℕ, 0 < d ∧ 2*d < z.1 ∧
      2*A094870 (z.1-d) = z.2 + A094870 (z.1-2*d) ∧ z.2 < A094870 (z.1-2*d)
  let D := E.filter down
  have hs : D ⊆ E := filter_subset _ _
  have hD (z : ℕ × ℕ) (hz : z ∈ D) : down z := (mem_filter.mp hz).2
  unfold down at hD
  choose! d hd using hD
  let g : ℕ × ℕ → ℕ × ℕ := fun z => (z.1-2*d z, A094870 (z.1-d z))
  have hg (z : ℕ × ℕ) (hz : z ∈ D) : g z ∈ E ∧ (g z).1 ≤ z.1 := by
    obtain ⟨h1,h2,h3,h4⟩ := hd z hz
    obtain ⟨_,hu,hv,_,_,hdiag⟩ := (hE z).mp (hs hz)
    refine ⟨(hE _).mpr ?_,Nat.sub_le _ _⟩
    dsimp only [g]
    refine ⟨by omega,by omega,by omega,by omega,?_,by omega⟩
    intro k _ hk he
    have he' := greedyInjective he
    omega
  have hinj : Set.InjOn g D := by
    intro z hz w hw he
    have hp : z.1-2*d z = w.1-2*d w := congrArg Prod.fst he
    have hq : z.1-d z = w.1-d w := greedyInjective (congrArg Prod.snd he)
    obtain ⟨_,hz1,hz2,_⟩ := hd z hz
    obtain ⟨_,hw1,hw2,_⟩ := hd w hw
    rw [hp,hq] at hz2
    exact Prod.ext (by omega) (by omega)
  have hc (z : ℕ × ℕ) (hz : z ∈ E) : 1 ≤ z.1 ∧ z.1 ≤ N :=
    ⟨((hE z).mp hz).1, ((hE z).mp hz).2.1⟩
  apply small_drops hh hN g hs hc hg hinj
  · apply le_trans (b := ((Icc 1 N) ×ˢ (range h)).card) _ (by simp [Nat.card_Icc])
    apply card_le_card_of_injOn (fun z => (z.1,d z))
    · intro z hz
      obtain ⟨hz,hlt⟩ := mem_filter.mp hz
      have h2 := (hd z hz).2.1
      dsimp only [g] at hlt
      change (z.1,d z) ∈ (Icc 1 N) ×ˢ (range h)
      exact mem_product.mpr ⟨mem_Icc.mpr (hc z (hs hz)),mem_range.mpr (by omega)⟩
    · intro z hz w hw he
      change (z.1,d z) = (w.1,d w) at he
      obtain ⟨he1,he2⟩ := Prod.mk.inj he
      apply hinj (mem_filter.mp hz).1 (mem_filter.mp hw).1
      unfold g
      rw [he1,he2]
  · apply hsparse
    intro z hz
    obtain ⟨hze,hzd⟩ := mem_sdiff.mp hz
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := (hE z).mp hze
    exact ⟨a1,a2,a3,a4,a5,a6,fun h => hzd (mem_filter.mpr ⟨hze,h⟩)⟩


private lemma many_cells {E : Finset (ℕ × ℕ)} {h : ℕ}
    (he : E.card ≤ h*h) (hh : 0 < h) (S : Finset ℕ)
    (f : ℕ → ℕ) (hi : Function.Injective f) (u : ℕ × ℕ → ℕ)
    (hf : ∀ i ∈ S, h ≤ (E.filter fun z => u z = f i).card) : S.card ≤ h := by
  let F := fun i => E.filter fun z => u z = f i
  have hd : (↑S : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro z h1 h2
    exact hne (hi ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
  have hs : S.biUnion F ⊆ E := by
    intro z hz
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp h).1
  have hc : S.card*h ≤ h*h := by
    calc
      _ = ∑ _i ∈ S, h := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ S, (F i).card := sum_le_sum hf
      _ = (S.biUnion F).card := (card_biUnion hd).symm
      _ ≤ _ := (card_le_card hs).trans he
  exact Nat.le_of_mul_le_mul_right hc hh

/-- Long displacements force many cells in a row or in a column. -/
theorem outlier_transfer {N h : ℕ} (hh : 0 < h) (E : Finset (ℕ × ℕ))
    (hE : ∀ z, z ∈ E ↔ 1 ≤ z.1 ∧ z.1 ≤ N ∧ 1 ≤ z.2 ∧ z.2 < A094870 z.1 ∧
      (∀ k, 1 ≤ k → k < z.1 → A094870 k ≠ z.2))
    (he : E.card ≤ h*h) :
    ((Icc 1 N).filter fun i => i+h < A094870 i).card ≤ h ∧
    ((Icc 1 N).filter fun i => A094870 i+h < i).card ≤ h := by
  constructor
  · apply many_cells he hh _ id Function.injective_id Prod.fst
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    let U := (Icc 1 (i-1)).image A094870
    let D := Icc 1 (A094870 i-1) \ U
    have hc : h ≤ D.card := by
      have hh' : Icc 1 (A094870 i-1) ⊆ D ∪ U := by
        intro v hv
        by_cases h : v ∈ U
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩)
      have hu : U.card ≤ (Icc 1 (i-1)).card := card_image_le
      have hle := (card_le_card hh').trans (card_union_le _ _)
      rw [Nat.card_Icc] at hle hu
      omega
    apply hc.trans
    apply card_le_card_of_injOn (fun v => (i,v))
    · intro v hv
      obtain ⟨hm,hno⟩ := mem_sdiff.mp hv
      obtain ⟨hvl,hvu⟩ := mem_Icc.mp hm
      change (i,v) ∈ E.filter (fun z => z.1 = i)
      refine mem_filter.mpr ⟨(hE _).mpr ?_,rfl⟩
      refine ⟨h1,h2,hvl,show v < A094870 i by omega,?_⟩
      intro k hl hk heq
      exact hno (mem_image.mpr ⟨k,mem_Icc.mpr ⟨hl,by change k < i at hk; omega⟩,heq⟩)
    · intro v _ w _ h
      exact congrArg Prod.snd h
  · apply many_cells he hh _ A094870 greedyInjective Prod.snd
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    let D := (Icc 1 (i-1)).filter fun j => A094870 i < A094870 j
    have hc : h ≤ D.card := by
      have hu : (Icc 1 (i-1) \ D).card ≤ (Icc 1 (A094870 i)).card := by
        apply card_le_card_of_injOn A094870 _ greedyInjective.injOn
        intro j hj
        obtain ⟨hm,hno⟩ := mem_sdiff.mp hj
        exact mem_Icc.mpr ⟨positiveValue (mem_Icc.mp hm).1,
          le_of_not_gt (fun he => hno (mem_filter.mpr ⟨hm,he⟩))⟩
      rw [card_sdiff_of_subset (show D ⊆ Icc 1 (i-1) from filter_subset _ _),
        Nat.card_Icc,Nat.card_Icc] at hu
      omega
    apply hc.trans
    apply card_le_card_of_injOn (fun j => (j,A094870 i))
    · intro j hj
      obtain ⟨hm,hgt⟩ := mem_filter.mp hj
      obtain ⟨hjl,hju⟩ := mem_Icc.mp hm
      change (j,A094870 i) ∈ E.filter (fun z => z.2 = A094870 i)
      refine mem_filter.mpr ⟨(hE _).mpr ?_,rfl⟩
      refine ⟨hjl,show j ≤ N by omega,positiveValue h1,hgt,?_⟩
      intro k hl hk heq
      have he' : k = i := greedyInjective heq
      change k < j at hk
      omega
    · intro j _ k _ h
      exact congrArg Prod.fst h


private theorem scale_lemma {N K : ℕ} (hk : 0 < K) (hN : 32*K*K ≤ N) :
    5*N*(N/(32*K*K)) ≤ (N/K)*(N/K) := by
  let z := N/K
  have hk' : K ≤ N := le_trans (by nlinarith) hN
  have hp : 0 < z := (Nat.one_le_div_iff hk).mpr hk'
  have hub : N ≤ 2*K*z := by
    have he := Nat.lt_mul_div_succ N hk
    change N < K*(z+1) at he
    nlinarith only [he,Nat.mul_le_mul_left K hp]
  have hn : N*N ≤ (2*K*z)*(2*K*z) := Nat.mul_le_mul hub hub
  apply Nat.le_of_mul_le_mul_left _ (show 4*K*K > 0 by positivity)
  calc
    4*K*K*(5*N*(N/(32*K*K))) = N*((20*K*K)*(N/(32*K*K))) := by ring
    _ ≤ N*((32*K*K)*(N/(32*K*K))) := by gcongr; omega
    _ ≤ N*N := Nat.mul_le_mul_left _ (Nat.mul_div_le N _)
    _ ≤ _ := hn.trans_eq (by unfold z; ring)


private lemma ranks (S : Finset ℕ) :
    S.card * S.card ≤ 2 * (∑ v ∈ S, (S.filter fun x => x ≤ v).card) := by
  let f := fun x v : ℕ => if x ≤ v then (1 : ℕ) else 0
  have he (v : ℕ) : (S.filter fun x => x ≤ v).card = ∑ x ∈ S, f x v := by
    unfold f
    rw [← sum_filter, sum_const,smul_eq_mul,mul_one]
  simp_rw [he]
  have hc : (∑ v ∈ S, ∑ x ∈ S, (1 : ℕ)) ≤ ∑ v ∈ S, ∑ x ∈ S, (f x v + f v x) := by
    apply sum_le_sum
    intro v _
    apply sum_le_sum
    intro x _
    unfold f
    split_ifs <;> omega
  simp only [sum_const,smul_eq_mul,mul_one,sum_add_distrib] at hc
  rw [show (∑ v ∈ S, ∑ x ∈ S, f v x) = ∑ v ∈ S, ∑ x ∈ S, f x v from sum_comm] at hc
  omega

/-- Each set of labels left unused through t forces at least a triangle
of skipped cells on or above the diagonal. -/
theorem holes_triangle {N t : ℕ} (ht : t ≤ N) (E : Finset (ℕ × ℕ))
    (hE : ∀ z, z ∈ E ↔ 1 ≤ z.1 ∧ z.1 ≤ N ∧ 1 ≤ z.2 ∧ z.2 < A094870 z.1 ∧
      (∀ k, 1 ≤ k → k < z.1 → A094870 k ≠ z.2) ∧ z.1 ≤ z.2)
    (S : Finset ℕ) (hS : ∀ v ∈ S, 1 ≤ v ∧ v ≤ t ∧
      ∀ i, 1 ≤ i → i ≤ t → A094870 i ≠ v) :
    S.card*S.card ≤ 2*E.card := by
  let F := fun v => E.filter (fun z => z.2 = v)
  have hcount (v : ℕ) (hv : v ∈ S) : (S.filter fun x => x ≤ v).card ≤ (F v).card := by
    obtain ⟨hl,hu,hh⟩ := hS v hv
    let D := (Icc 1 v).filter fun j => v < A094870 j
    let C := Icc 1 v \ D
    let R := S.filter fun x => x ≤ v
    have hsub : C.image A094870 ∪ R ⊆ Icc 1 v := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        obtain ⟨hm,hn⟩ := mem_sdiff.mp hj
        exact mem_Icc.mpr ⟨positiveValue (mem_Icc.mp hm).1,
          le_of_not_gt (fun hg => hn (mem_filter.mpr ⟨hm,hg⟩))⟩
      · obtain ⟨hx',he⟩ := mem_filter.mp h
        exact mem_Icc.mpr ⟨(hS x hx').1,he⟩
    have hd : Disjoint (C.image A094870) R := by
      apply disjoint_left.mpr
      intro x h h'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_sdiff.mp hj).1
      exact (hS _ (mem_filter.mp h').1).2.2 j h1 (by omega) rfl
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hd,card_image_of_injective _ greedyInjective] at hc
    unfold C at hc
    rw [card_sdiff_of_subset (show D ⊆ Icc 1 v from filter_subset _ _)] at hc
    have he : R.card ≤ D.card := by omega
    apply he.trans
    apply card_le_card_of_injOn (fun j => (j,v))
    · intro j hj
      obtain ⟨hm,hgt⟩ := mem_filter.mp hj
      obtain ⟨h1,h2⟩ := mem_Icc.mp hm
      change (j,v) ∈ F v
      refine mem_filter.mpr ⟨(hE _).mpr ?_,rfl⟩
      exact ⟨h1,h2.trans (hu.trans ht),hl,hgt,
        fun k hk hk' => hh k hk ((show k < j from hk').le.trans (h2.trans hu)),h2⟩
    · intro j _ k _ heq
      exact congrArg Prod.fst heq
  have hd : (↑S : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro z h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hs : S.biUnion F ⊆ E := by
    intro z hz
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp h).1
  have htotal := card_le_card hs
  rw [card_biUnion hd] at htotal
  exact (ranks S).trans (Nat.mul_le_mul_left 2 ((sum_le_sum hcount).trans htotal))


theorem upper_to_all {N h : ℕ} (hh : h ≤ N)
    (U E : Finset (ℕ × ℕ))
    (hU : ∀ z, z ∈ U ↔ 1 ≤ z.1 ∧ z.1 ≤ N ∧ 1 ≤ z.2 ∧ z.2 < A094870 z.1 ∧
      (∀ k, 1 ≤ k → k < z.1 → A094870 k ≠ z.2) ∧ z.1 ≤ z.2)
    (hE : ∀ z, z ∈ E ↔ 1 ≤ z.1 ∧ z.1 ≤ N ∧ 1 ≤ z.2 ∧ z.2 < A094870 z.1 ∧
      (∀ k, 1 ≤ k → k < z.1 → A094870 k ≠ z.2))
    (hcard : U.card ≤ h*h) : E.card ≤ 5*N*h := by
  classical
  let S := fun t : ℕ => (Icc 1 (t-1)).filter fun v =>
    ∀ i, A094870 i = v → 1 ≤ i → i ≤ t-1 → False
  let F := fun t : ℕ => (S t).image (fun v => (t,v))
  have hf (t : ℕ) (ht : t ∈ Icc 1 N) : (F t).card ≤ 2*h := by
    have htn := (mem_Icc.mp ht).2
    have hsq : (S t).card * (S t).card ≤ 2*U.card := by
      apply holes_triangle (t := t-1) (by omega) U hU
      intro v hv
      obtain ⟨hv,hm⟩ := mem_filter.mp hv
      exact ⟨(mem_Icc.mp hv).1,(mem_Icc.mp hv).2,fun i h1 h2 he => hm i he h1 h2⟩
    apply le_trans (card_image_le (s := S t))
    nlinarith [Nat.zero_le ((S t).card*h)]
  have hsub : E ⊆ U ∪ (Icc 1 N).biUnion F := by
    intro z hz
    obtain ⟨h1,h2,h3,h4,h5⟩ := (hE z).mp hz
    rcases le_or_gt z.1 z.2 with h|h
    · exact mem_union_left _ ((hU z).mpr ⟨h1,h2,h3,h4,h5,h⟩)
    · refine mem_union_right _ (mem_biUnion.mpr ⟨z.1,mem_Icc.mpr ⟨h1,h2⟩,?_⟩)
      exact mem_image.mpr ⟨z.2,mem_filter.mpr ⟨mem_Icc.mpr ⟨h3,by omega⟩,
        fun i he hi hi' => h5 i hi (by omega) he⟩,rfl⟩
  have hle : ((Icc 1 N).biUnion F).card ≤ N*(2*h) := by
    calc
      _ ≤ ∑ t ∈ Icc 1 N, (F t).card := card_biUnion_le
      _ ≤ ∑ _t ∈ Icc 1 N, 2*h := sum_le_sum hf
      _ = _ := by rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  nlinarith only [hcard,hc,hle,Nat.mul_le_mul_right h hh,Nat.zero_le (N*h)]

/-- Upper skips with no decreasing blocker and some middle value ahead of its position. -/
def H1 : Prop := ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M, ∀ C : Finset (ℕ × ℕ),
    (∀ z ∈ C, 1 ≤ z.1 ∧ z.1 ≤ N ∧ 1 ≤ z.2 ∧ z.2 < A094870 z.1 ∧
      (∀ k, 1 ≤ k → k < z.1 → A094870 k ≠ z.2) ∧ z.1 ≤ z.2 ∧
      ¬ (∃ d : ℕ, 0 < d ∧ 2*d < z.1 ∧
      2*A094870 (z.1-d) = z.2 + A094870 (z.1-2*d) ∧ z.2 < A094870 (z.1-2*d))) →
    (∀ z ∈ C, ∃ d : ℕ, 0 < d ∧ 2*d < z.1 ∧
      2*A094870 (z.1-d) = z.2 + A094870 (z.1-2*d) ∧ z.1-d < A094870 (z.1-d)) → C.card ≤ (N/K)*(N/K)

/-- Upper skips with no decreasing blocker and no middle value ahead of its position. -/
def H2 : Prop := ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M, ∀ C : Finset (ℕ × ℕ),
    (∀ z ∈ C, 1 ≤ z.1 ∧ z.1 ≤ N ∧ 1 ≤ z.2 ∧ z.2 < A094870 z.1 ∧
      (∀ k, 1 ≤ k → k < z.1 → A094870 k ≠ z.2) ∧ z.1 ≤ z.2 ∧
      ¬ (∃ d : ℕ, 0 < d ∧ 2*d < z.1 ∧
      2*A094870 (z.1-d) = z.2 + A094870 (z.1-2*d) ∧ z.2 < A094870 (z.1-2*d))) →
    (∀ z ∈ C, ¬ (∃ d : ℕ, 0 < d ∧ 2*d < z.1 ∧
      2*A094870 (z.1-d) = z.2 + A094870 (z.1-2*d) ∧ z.1-d < A094870 (z.1-d))) → C.card ≤ (N/K)*(N/K)

theorem both_tails (ahead : H1) (behind : H2) (K : ℕ) (hK : 0 < K) :
    ∃ M : ℕ, ∀ N ≥ M,
      ((Icc 1 N).filter fun i => i+N/K < A094870 i).card ≤ N/K ∧
      ((Icc 1 N).filter fun i => A094870 i+N/K < i).card ≤ N/K := by
  classical
  let V := 32*K*K
  have hv : 0 < V := by unfold V; positivity
  let W := 32*V*V
  have hw : 0 < W := by unfold W; positivity
  obtain ⟨A,hA⟩ := ahead W hw
  obtain ⟨B,hB⟩ := behind W hw
  refine ⟨max W (max A B),?_⟩
  intro N hn
  have hN : W ≤ N := by omega
  have hVN : V ≤ N := le_trans (by unfold W; nlinarith) hN
  have hKN : K ≤ N := le_trans (by unfold V; nlinarith) hVN
  let h := N/W
  have hh : 0 < h := (Nat.one_le_div_iff hw).mpr hN
  let E := ((Icc 1 N) ×ˢ Icc 1 ((Icc 1 N).sup A094870)).filter
    (fun z => z.2 < A094870 z.1 ∧ ∀ k, 1 ≤ k → k < z.1 → A094870 k ≠ z.2)
  have hE (z : ℕ × ℕ) : z ∈ E ↔ 1 ≤ z.1 ∧ z.1 ≤ N ∧ 1 ≤ z.2 ∧ z.2 < A094870 z.1 ∧
      (∀ k, 1 ≤ k → k < z.1 → A094870 k ≠ z.2) := by
    constructor
    · intro hz
      obtain ⟨hm,hg,hu⟩ := mem_filter.mp hz
      obtain ⟨ht,hv⟩ := mem_product.mp hm
      exact ⟨(mem_Icc.mp ht).1,(mem_Icc.mp ht).2,(mem_Icc.mp hv).1,hg,hu⟩
    · rintro ⟨hl,hu,hv,hg,hno⟩
      have ht := mem_Icc.mpr ⟨hl,hu⟩
      have hs : A094870 z.1 ≤ (Icc 1 N).sup A094870 := le_sup ht
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ht,mem_Icc.mpr ⟨hv,hg.le.trans hs⟩⟩,hg,hno⟩
  have hsparse (C : Finset (ℕ × ℕ)) (hc : ∀ z ∈ C, 1 ≤ z.1 ∧ z.1 ≤ N ∧ 1 ≤ z.2 ∧ z.2 < A094870 z.1 ∧
      (∀ k, 1 ≤ k → k < z.1 → A094870 k ≠ z.2) ∧ z.1 ≤ z.2 ∧
      ¬ (∃ d : ℕ, 0 < d ∧ 2*d < z.1 ∧
      2*A094870 (z.1-d) = z.2 + A094870 (z.1-2*d) ∧ z.2 < A094870 (z.1-2*d))) : C.card ≤ 2*(h*h) := by
    let P := fun z : ℕ × ℕ => ∃ d : ℕ, 0 < d ∧ 2*d < z.1 ∧
      2*A094870 (z.1-d) = z.2 + A094870 (z.1-2*d) ∧ z.1-d < A094870 (z.1-d)
    let U := C.filter P
    let V := C.filter (fun z => ¬ P z)
    have hU : U.card ≤ h*h := hA N (by omega) U
      (fun z hz => hc z (mem_filter.mp hz).1) (fun z hz => (mem_filter.mp hz).2)
    have hV : V.card ≤ h*h := hB N (by omega) V
      (fun z hz => hc z (mem_filter.mp hz).1) (fun z hz => (mem_filter.mp hz).2)
    have hs : C ⊆ U ∪ V := by
      intro z hz
      rcases em (P z) with hu|hv
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,hu⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,hv⟩)
    have he := (card_le_card hs).trans (card_union_le _ _)
    omega
  let T := E.filter fun z => z.1 ≤ z.2
  have hT (z : ℕ × ℕ) : z ∈ T ↔ 1 ≤ z.1 ∧ z.1 ≤ N ∧ 1 ≤ z.2 ∧ z.2 < A094870 z.1 ∧
      (∀ k, 1 ≤ k → k < z.1 → A094870 k ≠ z.2) ∧ z.1 ≤ z.2 := by
    simp only [T,mem_filter,hE]
    tauto
  have hu := rising_bound hh (Nat.div_le_self _ _) T hT hsparse
  have hcard : T.card ≤ (N/V)*(N/V) := hu.trans (scale_lemma hv hN)
  have he := upper_to_all (Nat.div_le_self _ _) T E hT hE hcard
  exact outlier_transfer ((Nat.one_le_div_iff hK).mpr hKN) E hE
    (he.trans (scale_lemma hK hVN))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095689.main := by
  intro ahead behind
  apply limitFromOutliers
  · intro K hk
    obtain ⟨M,hM⟩ := both_tails ahead behind K hk
    exact ⟨M,fun N hN => (hM N hN).1⟩
  · intro K hk
    obtain ⟨M,hM⟩ := both_tails ahead behind K hk
    exact ⟨M,fun N hN => (hM N hN).2⟩

end OMA.R_oeis_a095689_R3
