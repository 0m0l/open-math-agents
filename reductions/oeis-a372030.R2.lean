import OMAStatements.S_oeis_a372030

-- Reduction oeis-a372030.R2 of A372030
-- Credit: @a458312
-- uses note #2478858
-- uses note #2622396

/-!
## A mean absolute error criterion for A372030

For each candidate m choose a reference line of slope p/q and a prefix
reaching height 2m. H1 bounds the cost of omitting m on this prefix.
H2 only concerns the total absolute deviation of the even terms from
the line. Both the slope and the length may depend on the scale m.

The translated intervals in notes 2478858 and 2622396 at
https://lefttosolve.com/p/oeis-a372030 motivate H1.
-/

namespace OMA.R_oeis_a372030_R2

open OMA.S_oeis_a372030

/-- A missing label forces positive total deviation via two triangular weights. -/
def H1 : Prop :=
  ∀ (m N : ℕ) (p q : ℤ), 0 < p → 0 < q → 1 ≤ m → 2*(q*m) ≤ p*N →
    (∀ n : ℕ, 1 ≤ n → n < 2*N → a n ≠ m) →
    2*q*(2*q-p)*(m:ℤ)^2 ≤ 48*p*(∑ i ∈ Finset.Icc 1 N, |q*a (2*i)-p*i|) + 18*p^2 + 9*p*q

/-- A linear fit to the even entries at each scale, with a quadratic error budget. -/
def H2 : Prop :=
  ∀ m : ℕ, 200 ≤ m → ∃ (N : ℕ) (p q : ℤ), 0 < p ∧ 0 < q ∧ 100*p ≤ 161*q ∧
    2*(q*m) ≤ p*N ∧ 100*(∑ i ∈ Finset.Icc 1 N, |q*a (2*i)-p*i|) ≤ q*(m:ℤ)^2

/-! The basic sequence lemmas through greedy_alternative are extracted
from reduction oeis-a372030.R1.H1.R1, with credit to the author of PR 185175.
https://github.com/lefttosolve2/open-math-agents/pull/185175 -/

lemma terms_length (k : ℕ) : (terms k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [terms, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma getD_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma terms_getD_succ {k i : ℕ} (hi : i < 2 * k + 1) :
    (terms (k + 1)).getD i 0 = (terms k).getD i 0 := by
  simp only [terms]
  exact getD_append_left (by rw [terms_length]; exact hi)

lemma terms_getD_le {k k' i : ℕ} (hkk : k ≤ k') (hi : i < 2 * k + 1) :
    (terms k').getD i 0 = (terms k).getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, terms_getD_succ (by omega), ih (by omega)]

lemma a_eq_terms_getD {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ 2 * k + 1) :
    a n = (terms k).getD (n - 1) 0 := by
  unfold a
  by_cases h : k ≤ n
  · exact terms_getD_le h (by omega)
  · exact (terms_getD_le (by omega) (by omega)).symm

lemma a_one : a 1 = 1 := by
  rw [a_eq_terms_getD (k := 0) (by omega) (by omega)]
  rfl

private lemma list_mem_le_foldr_max {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private lemma choose_set_nonempty (L : List ℕ) (n : ℕ) (hy : 0 < L.getD (n - 1) 0) :
    ({m : ℕ | 0 < m ∧ m ∉ L ∧ 0 < op m (L.getD (n - 1) 0) ∧
      op m (L.getD (n - 1) 0) ∉ L ∧ op m (L.getD (n - 1) 0) ≠ m}).Nonempty := by
  refine ⟨L.foldr max 0 + 1, ?_⟩
  have h1 : 0 < L.foldr max 0 + 1 := by omega
  have h2 : L.foldr max 0 + 1 ∉ L := fun hmem => by
    have := list_mem_le_foldr_max hmem; omega
  have h3 : 0 < op (L.foldr max 0 + 1) (L.getD (n - 1) 0) := by
    unfold op; omega
  have h4 : op (L.foldr max 0 + 1) (L.getD (n - 1) 0) ∉ L := fun hmem => by
    have := list_mem_le_foldr_max hmem; unfold op at this; omega
  have h5 : op (L.foldr max 0 + 1) (L.getD (n - 1) 0) ≠ L.foldr max 0 + 1 := by
    unfold op; omega
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma choose_spec (L : List ℕ) (n : ℕ) (hy : 0 < L.getD (n - 1) 0) :
    let m := choose L n
    0 < m ∧ m ∉ L ∧ 0 < op m (L.getD (n - 1) 0) ∧
    op m (L.getD (n - 1) 0) ∉ L ∧ op m (L.getD (n - 1) 0) ≠ m :=
  Nat.sInf_mem (choose_set_nonempty L n hy)

private lemma choose_min {L : List ℕ} {n v : ℕ} (hy : 0 < L.getD (n - 1) 0)
    (hv_pos : 0 < v) (hv_not : v ∉ L) (hv_lt : v < choose L n) :
    v + L.getD (n - 1) 0 ∈ L := by
  by_contra hnot
  have hmem : v ∈ {m : ℕ | 0 < m ∧ m ∉ L ∧ 0 < op m (L.getD (n - 1) 0) ∧
      op m (L.getD (n - 1) 0) ∉ L ∧ op m (L.getD (n - 1) 0) ≠ m} := by
    refine ⟨hv_pos, hv_not, ?_, hnot, ?_⟩
    · unfold op; omega
    · unfold op; omega
  have hle : choose L n ≤ v := Nat.sInf_le hmem
  omega

private lemma getD_mem_of_lt {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

lemma terms_pos_nodup (k : ℕ) : (∀ x ∈ terms k, 0 < x) ∧ (terms k).Nodup := by
  induction k with
  | zero =>
    constructor
    · intro x hx
      simp [terms] at hx
      omega
    · simp [terms]
  | succ k ih =>
    rcases ih with ⟨hpos, hnodup⟩
    have hlen : k < (terms k).length := by rw [terms_length]; omega
    have hy : 0 < (terms k).getD k 0 := hpos _ (getD_mem_of_lt hlen)
    have hspec := choose_spec (terms k) (k + 1) (by simpa using hy)
    rcases hspec with ⟨hm_pos, hm_not, hop_pos, hop_not, hne⟩
    simp only [terms]
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with hxL | hxR
      · exact hpos x hxL
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxR
        rcases hxR with rfl | rfl
        · exact hm_pos
        · simpa using hop_pos
    · rw [List.nodup_append]
      refine ⟨hnodup, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true]
        exact ⟨fun h => hne (by simpa using h.symm), not_false⟩
      · intro x hxL y hyR heq
        subst heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hyR
        rcases hyR with rfl | rfl
        · exact hm_not hxL
        · exact hop_not hxL

lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  rw [a_eq_terms_getD hn (by omega : n ≤ 2 * n + 1)]
  have hlen : n - 1 < (terms n).length := by rw [terms_length]; omega
  exact (terms_pos_nodup n).1 _ (getD_mem_of_lt hlen)

lemma a_injOn : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj hij
  have hi' : 1 ≤ i := hi
  have hj' : 1 ≤ j := hj
  let k := max i j
  rw [a_eq_terms_getD hi' (by omega : i ≤ 2 * k + 1),
      a_eq_terms_getD hj' (by omega : j ≤ 2 * k + 1)] at hij
  have hil : i - 1 < (terms k).length := by rw [terms_length]; omega
  have hjl : j - 1 < (terms k).length := by rw [terms_length]; omega
  rw [List.getD_eq_getElem _ _ hil, List.getD_eq_getElem _ _ hjl] at hij
  have heq : (⟨i - 1, hil⟩ : Fin (terms k).length) = ⟨j - 1, hjl⟩ :=
    (List.nodup_iff_injective_getElem.mp (terms_pos_nodup k).2) hij
  have hval : i - 1 = j - 1 := congrArg Fin.val heq
  omega

lemma a_even_eq_choose {k : ℕ} (hk : 1 ≤ k) :
    a (2 * k) = choose (terms (k - 1)) k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [a_eq_terms_getD (k := m + 1) (by omega) (by omega)]
  simp only [terms]
  have hidx : 2 * (m + 1) - 1 = (terms m).length := by rw [terms_length]; omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

lemma a_recurrence {k : ℕ} (hk : 1 ≤ k) :
    a (2 * k + 1) = a (2 * k) + a k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [a_even_eq_choose hk]
  rw [a_eq_terms_getD (n := 2 * (m + 1) + 1) (k := m + 1) (by omega) (by omega)]
  rw [a_eq_terms_getD (n := m + 1) (k := m) (by omega) (by omega)]
  simp only [terms]
  have hidx : 2 * (m + 1) + 1 - 1 = (terms m).length + 1 := by rw [terms_length]; omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [op]

lemma mem_terms_iff {k x : ℕ} :
    x ∈ terms k ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 * k + 1 ∧ a j = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hlen : i < 2 * k + 1 := by rw [← terms_length k]; exact hi
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [a_eq_terms_getD (n := i + 1) (k := k) (by omega) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rintro ⟨j, hj1, hj2, rfl⟩
    rw [a_eq_terms_getD hj1 hj2]
    exact getD_mem_of_lt (by rw [terms_length]; omega)

lemma greedy_alternative {k v : ℕ} (hk : 1 ≤ k) (hv : 1 ≤ v) (hlt : v < a (2 * k)) :
    ∃ j, 1 ≤ j ∧ j < 2 * k ∧ (a j = v ∨ a j = v + a k) := by
  obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k - 1, by omega⟩
  by_cases hmem : v ∈ terms u
  · obtain ⟨j, hj, hle, he⟩ := mem_terms_iff.mp hmem
    exact ⟨j, hj, by omega, Or.inl he⟩
  have hy := a_eq_terms_getD (n := u + 1) (k := u) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hy
  rw [a_even_eq_choose hk, Nat.add_sub_cancel] at hlt
  have hx := choose_min (L := terms u) (n := u + 1)
    (by rw [Nat.add_sub_cancel, ← hy]; exact a_pos hk) hv hmem hlt
  simp only [Nat.add_sub_cancel, ← hy] at hx
  obtain ⟨j, hj, hle, he⟩ := mem_terms_iff.mp hx
  exact ⟨j, hj, by omega, Or.inr he⟩

/-! ## Small values certified by the greedy rule -/

lemma certified_choice (l : List ℕ) (k x : ℕ)
    (hy : 0 < l.getD k 0) (hx : 0 < x)
    (h : x ∉ l) (h' : x + l.getD k 0 ∉ l)
    (hm : ∀ t ∈ List.range x, t = 0 ∨ t ∈ l ∨ t + l.getD k 0 ∈ l) :
    choose l (k+1) = x := by
  let S := {t : ℕ | 0 < t ∧ t ∉ l ∧ 0 < op t (l.getD k 0) ∧ op t (l.getD k 0) ∉ l ∧
    op t (l.getD k 0) ≠ t}
  have hh : x ∈ S := by
    refine ⟨hx,h,?_,h',?_⟩ <;> unfold op <;> omega
  unfold OMA.S_oeis_a372030.choose
  rw [Nat.add_sub_cancel]
  change sInf S = x
  apply le_antisymm (Nat.sInf_le hh)
  by_contra! hlt
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨x,hh⟩
  rcases hm (sInf S) (List.mem_range.mpr hlt) with h0|h1|h2
  · exact hs.1.ne' h0
  · exact hs.2.1 h1
  · exact hs.2.2.2.1 h2

lemma finite_certificate (b : List ℕ) (N : ℕ) (ha : b.take 1 = [1])
    (step : ∀ k ∈ List.range N,
      let l := b.take (2*k+1)
      let x := b.getD (2*k+1) 0
      let d := l.getD k 0
      0 < d ∧ 0 < x ∧ x ∉ l ∧ x+d ∉ l ∧ b.take (2*(k+1)+1) = l ++ [x,x+d] ∧
        ∀ t ∈ List.range x, t = 0 ∨ t ∈ l ∨ t+d ∈ l)
    (covered : ∀ v ∈ List.range 200, v = 0 ∨ v ∈ b.take (2*N+1)) :
    ∀ m : ℕ, 1 ≤ m → m < 200 → ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2*N+1 ∧ a j = m := by
  have agrees (n : ℕ) (hn : n ≤ N) : terms n = b.take (2*n+1) := by
    induction n with
    | zero => exact ha.symm
    | succ k ih =>
      have s := step k (List.mem_range.mpr hn)
      dsimp only at s
      obtain ⟨hd,hx,h1,h2,he,hm⟩ := s
      rw [terms, ih (by omega), certified_choice _ _ _ hd hx h1 h2 hm]
      exact he.symm
  intro m hm hm'
  have := (covered m (List.mem_range.mpr hm')).resolve_left (by omega)
  rw [← agrees N le_rfl] at this
  exact mem_terms_iff.mp this

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem finite200 : ∀ m : ℕ, 1 ≤ m → m < 200 →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 251 ∧ a j = m := by
  apply finite_certificate [
    1,2,3,4,6,5,8,7,11,9,15,12,17,10,18,13,20,14,
    25,19,28,16,31,21,33,22,39,24,34,23,41,27,40,26,46,29,
    43,30,55,32,51,35,63,36,52,37,68,38,59,42,75,44,66,45,
    84,47,71,48,82,49,72,50,91,53,80,54,94,57,83,56,102,58,
    87,60,103,62,92,61,116,64,96,67,118,65,100,69,132,70,106,73,
    125,74,111,76,144,77,115,78,137,79,121,81,156,85,129,86,152,88,
    133,89,173,93,140,90,161,95,143,97,179,98,147,99,171,101,151,104,
    195,105,158,107,187,108,162,109,203,110,167,113,196,112,168,114,216,117,
    175,119,206,120,180,122,225,123,185,126,218,127,188,124,240,128,192,130,
    226,131,198,134,252,135,200,136,236,138,207,139,271,141,211,142,248,146,
    219,145,270,148,222,149,260,153,229,150,294,154,231,157,272,155,233,159,
    296,160,239,163,284,164,245,165,321,166,251,169,298,170,256,172,324,174,
    262,176,309,177,266,178,351,181,274,182,322,183,273,184,345,186,281,189,
    332,190,287,191,370,193,291,194,341,201,300,197,368,202,303,199,350] 125
  · rfl
  · decide +kernel
  · decide +kernel

variable {p q : ℤ} {m : ℕ}

lemma small_error_criterion (hp : 0 < p) (hq : 0 < q) (hm : 100 ≤ m)
    (hc : 100*p ≤ 161*q) {D : ℤ} (hd : 100*D ≤ q*(m:ℤ)^2) :
    48*p*D + 18*p^2 + 9*p*q < 2*q*(2*q-p)*(m:ℤ)^2 := by
  have h0 := mul_le_mul_of_nonneg_left hd hp.le
  have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ q*(m:ℤ)^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hc hp.le
  have h3 := mul_le_mul_of_nonneg_right hc hq.le
  have h4 : 10000 ≤ (m:ℤ)^2 := by nlinarith [show (100:ℤ) ≤ m by omega]
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg q)
  have h6 : 0 < q^2 := by positivity
  linarith only [h0,h1,h2,h3,h5,h6]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372030.main := by
  intro lower upper
  refine ⟨fun i hi => a_pos hi, a_injOn, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_cases h : m < 200
  · obtain ⟨j,hj,_,he⟩ := finite200 m hm h
    exact ⟨j,hj,he⟩
  obtain ⟨N,p,q,hp,hq,hc,hN,hd⟩ := upper m (by omega)
  by_contra miss
  apply (small_error_criterion hp hq (by omega : 100 ≤ m) hc hd).not_ge
  exact lower m N p q hp hq hm hN (fun n hn _ he => miss ⟨n,hn,he⟩)

end OMA.R_oeis_a372030_R2
