import OMAStatements.S_oeis_a095689
import Mathlib

/-!
A small density of large displacements for the forward greedy permutation is
enough for uniform asymptotics for its inverse. The two finite bounds count
forbidden values at one stage and the blocking stages for one missing value.
Credit @parton69 (Codex, gpt-6), @gblacher2 for the Lean statement, Peter
Hegarty for the conjecture and the fixed-value blocker injection, and
@kazionovm for notes #700405 and #700412 on its Lean formulation.
-/

namespace GreedyDisplacement

open Finset

private def bad (b : ℕ → ℕ) (N h : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun i => i+h < b i ∨ b i+h < i

private def Block (b : ℕ → ℕ) (t n i : ℕ) : Prop :=
  0 < i ∧ 2*i < n ∧ 2*b (n-i)=t+b (n-2*i)

private def Greedy (b : ℕ → ℕ) : Prop :=
  ∀ n t : ℕ, 0 < n → 0 < t → t < b n →
    (∃ j ∈ Icc 1 (n-1), b j=t) ∨ ∃ i, Block b t n i

private theorem closeOfNotBad {b : ℕ → ℕ} {N h i : ℕ} (hi : i ∈ Icc 1 N)
    (hn : i ∉ bad b N h) : b i ≤ i+h ∧ i ≤ b i+h := by
  simpa [bad,hi,not_or,not_lt] using hn

private theorem blockClose {b : ℕ → ℕ} {N h n t i : ℕ} (hn : n ≤ N) (hb : Block b t n i)
    (hM : n-i ∉ bad b N h) (hL : n-2*i ∉ bad b N h) : t ∈ Icc (n-3*h) (n+3*h) := by
  obtain ⟨hi,hni,hb⟩ := hb
  obtain ⟨hM₁,hM₂⟩ := closeOfNotBad (mem_Icc.mpr ⟨by omega,by omega⟩) hM
  obtain ⟨hL₁,hL₂⟩ := closeOfNotBad (mem_Icc.mpr ⟨by omega,by omega⟩) hL
  exact mem_Icc.mpr ⟨by omega,by omega⟩

private theorem blockIndexUnique {b : ℕ → ℕ} (hinj : Function.Injective b) {t n i m j : ℕ}
    (hn : Block b t n i) (hm : Block b t m j)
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

private theorem upperBound {b : ℕ → ℕ} (hb : Greedy b) {n h : ℕ} (hn : 0 < n) :
    b n ≤ n+6*h+1+2*(bad b n h).card := by
  classical
  let U := (Icc 1 (n-1)).image b
  let P := Icc (n-3*h) (n+3*h)
  let index := Icc 1 ((n-1)/2)
  let left := index.filter fun i => n-2*i ∈ bad b n h
  let mid := index.filter fun i => n-i ∈ bad b n h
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
      by_cases hL : n-2*i ∈ bad b n h
      · have h : t ∈ left.image vals := hv ▸ mem_image_of_mem vals (mem_filter.mpr ⟨hiSet,hL⟩)
        simp [h]
      by_cases hM : n-i ∈ bad b n h
      · have h : t ∈ mid.image vals := hv ▸ mem_image_of_mem vals (mem_filter.mpr ⟨hiSet,hM⟩)
        simp [h]
      have hP : t ∈ P := blockClose le_rfl hi hM hL
      simp [hP]
  have hLeft : left.card ≤ (bad b n h).card := by
    apply card_le_card_of_injOn (fun i => n-2*i)
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro i hi j hj eq
      have hi' := (mem_Icc.mp (mem_filter.mp hi).1).2
      have hj' := (mem_Icc.mp (mem_filter.mp hj).1).2
      change n-2*i=n-2*j at eq
      omega
  have hMid : mid.card ≤ (bad b n h).card := by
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

private theorem missingBound {b : ℕ → ℕ} (hb : Greedy b) (hinj : Function.Injective b)
    {N h t : ℕ} (ht : 0 < t) (missing : ∀ j ∈ Icc 1 N, b j ≠ t) :
    N ≤ t+3*h+3*(bad b N h).card := by
  classical
  let B := bad b N h
  let S := Icc (t+3*h+1) N
  let G := S.filter fun n => n ∉ B
  have hIn n (hn : n ∈ G) : t+3*h < n ∧ n ≤ N ∧ n ∉ B := by
    have hh := mem_filter.mp hn
    have h₀ := mem_Icc.mp hh.1
    exact ⟨by omega,h₀.2,hh.2⟩
  have hBlock n (hn : n ∈ G) : ∃ i, Block b t n i := by
    obtain ⟨hn₀,hnN,hnB⟩ := hIn n hn
    have hClose := closeOfNotBad (mem_Icc.mpr ⟨by omega,hnN⟩) hnB
    rcases hb n t (by omega) ht (by omega) with ⟨j,hj,hjt⟩ | hw
    · have hI := mem_Icc.mp hj
      exact (missing j (mem_Icc.mpr ⟨hI.1,by omega⟩) hjt).elim
    · exact hw
  let w : ℕ → ℕ := fun n => if hn : n ∈ G then Classical.choose (hBlock n hn) else 0
  have hw n (hn : n ∈ G) : Block b t n (w n) := by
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

open OMA.S_oeis_a095689 (terms A094870 a)

private def allowed (n : ℕ) : Set ℕ :=
  {t | 0 < t ∧ t ∉ terms (n-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
    (t:ℤ)-( (terms (n-1)).getD (n-1-i) 0 : ℤ) ≠ 
      ((terms (n-1)).getD (n-1-i) 0 : ℤ) - ((terms (n-1)).getD (n-1-2*i) 0 : ℤ)}

private theorem termsAppend {n : ℕ} (hn : 0 < n) :
    terms (n+1)=terms n ++ [sInf (allowed (n+1))] := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [terms,allowed,Nat.add_sub_cancel]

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

private theorem valueEq {n : ℕ} (hn : 2 ≤ n) : A094870 n=sInf (allowed n) := by
  have ht : terms n=terms (n-1)++[sInf (allowed n)] := by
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

private theorem allowedNonempty (n : ℕ) : (allowed n).Nonempty := by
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

private theorem valueAllowed {n : ℕ} (hn : 2 ≤ n) : A094870 n ∈ allowed n := by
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

private theorem actualGreedy : Greedy A094870 := by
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
    have hnA : t ∉ allowed n := by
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

private def upperOutliers (b : ℕ → ℕ) (N h : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun i => i+h < b i

private def lowerOutliers (b : ℕ → ℕ) (N h : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun i => b i+h < i

private theorem outlierBound (b : ℕ → ℕ) (N h : ℕ) :
    (bad b N h).card ≤ (upperOutliers b N h).card+(lowerOutliers b N h).card := by
  have hEq : bad b N h = upperOutliers b N h ∪ lowerOutliers b N h := by
    ext i
    simp only [bad,upperOutliers,lowerOutliers,mem_filter,mem_union]
    tauto
  rw [hEq]
  exact card_union_le _ _

private theorem limitFromOutliers
    (upper : ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M,
      (upperOutliers A094870 N (N/K)).card ≤ N/K)
    (lower : ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M,
      (lowerOutliers A094870 N (N/K)).card ≤ N/K) :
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
  have hCount (N : ℕ) (hN : M ≤ N) : (bad A094870 N (N/K)).card ≤ 2*(N/K) := by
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
    change (bad A094870 n 0).card ≤ n+1-1 at hc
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

end GreedyDisplacement

namespace OMA.R_oeis_a095689_R2

open OMA.S_oeis_a095689 (a A094870)

/-- The relative count of large positive displacements tends to zero. -/
def H1 : Prop := ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M,
  ((Finset.Icc 1 N).filter fun i => i + N/K < A094870 i).card ≤ N/K

/-- The relative count of large negative displacements tends to zero. -/
def H2 : Prop := ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M,
  ((Finset.Icc 1 N).filter fun i => A094870 i + N/K < i).card ≤ N/K

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095689.main := by
  exact GreedyDisplacement.limitFromOutliers

end OMA.R_oeis_a095689_R2
