import OMAReductions.R_arxiv_2504_08938_R1

/-! For a fixed finite box, each normalized path cost is affine in the
low weight divided by the weight gap. Its slope is the path length and
its intercept counts the high edges. Comparing these integer coefficients
gives finitely many test ratios. Above the largest test ratio, the common
shortest-path length cancels from the mixed difference.

Source problem: Matić, Radoičić and Stefanica, arXiv:2504.08938, Conjecture 1.4.
-/

namespace OMA.R_arxiv_2504_08938_R1_H3_R1

open scoped BigOperators

private lemma transfer_left {M a b c e : ℕ} (hb : b ≤ M) (hc : c ≤ M)
    {l t : ℝ} (hl : 0 ≤ l) (hlt : l < t)
    (hgap : ∀ i j : ℕ, 0 < i → i ≤ M → 0 < j → j ≤ M →
      l < (i : ℝ) / j → (i : ℝ) / j ≤ t → False)
    (ht : (a : ℝ)*t+c ≤ (b : ℝ)*t+e) : (a : ℝ)*l+c ≤ (b : ℝ)*l+e := by
  by_contra! hleft
  have hab : a < b := by
    by_contra! h
    have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    nlinarith only [ht, hleft, mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hlt.le)]
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hec : e < c := by
    have h' : (e : ℝ) < c := by
      nlinarith only [hleft, mul_nonneg (sub_nonneg.mpr hab'.le) hl]
    exact_mod_cast h'
  have hq : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hab
  apply hgap (c-e) (b-a) (by omega) (by omega) (by omega) (by omega)
  · rw [lt_div_iff₀ hq, Nat.cast_sub hec.le, Nat.cast_sub hab.le]
    nlinarith only [hleft]
  · rw [div_le_iff₀ hq, Nat.cast_sub hec.le, Nat.cast_sub hab.le]
    nlinarith only [ht]

private lemma transfer_right {M a b c e : ℕ} (ha : a ≤ M) (he : e ≤ M)
    {t u : ℝ} (ht0 : 0 < t) (htu : t < u)
    (hgap : ∀ i j : ℕ, 0 < i → i ≤ M → 0 < j → j ≤ M →
      t ≤ (i : ℝ) / j → (i : ℝ) / j < u → False)
    (ht : (a : ℝ)*t+c ≤ (b : ℝ)*t+e) : (a : ℝ)*u+c ≤ (b : ℝ)*u+e := by
  by_contra! hright
  have hba : b < a := by
    by_contra! h
    have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    nlinarith only [ht, hright, mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr htu.le)]
  have hba' : (b : ℝ) < a := by exact_mod_cast hba
  have hce : c < e := by
    by_contra! h
    have h' : (e : ℝ) ≤ c := by exact_mod_cast h
    nlinarith only [ht, h', mul_pos (sub_pos.mpr hba') ht0]
  have hq : (0 : ℝ) < ((a - b : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hba
  apply hgap (e-c) (a-b) (by omega) (by omega) (by omega) (by omega)
  · rw [le_div_iff₀ hq, Nat.cast_sub hce.le, Nat.cast_sub hba.le]
    nlinarith only [ht]
  · rw [div_lt_iff₀ hq, Nat.cast_sub hce.le, Nat.cast_sub hba.le]
    nlinarith only [hright]

private lemma least_eq {P : Type*} (line : P → ℝ) {cost : ℝ}
    (hcost : IsLeast (Set.range line) cost) (p : P) (hp : ∀ q, line p ≤ line q) :
    cost = line p := by
  refine le_antisymm (hcost.2 (Set.mem_range_self p)) ?_
  obtain ⟨q, rfl⟩ := hcost.1
  exact hp q

private lemma eventual_slope {P : Type*} [Finite P] [Nonempty P]
    (M : ℕ) (len count : P → ℕ) (hcount : ∀ p : P, count p ≤ M)
    (F : ℝ → ℝ) (hF : ∀ t : ℝ, IsLeast (Set.range fun p : P => (len p : ℝ)*t+count p) (F t))
    (p₀ : P) (h₀ : ∀ p : P, len p₀ ≤ len p) {t : ℝ} (ht : (M : ℝ) ≤ t) :
    F t = F M + (t-M)*len p₀ := by
  obtain ⟨p, hp⟩ := (hF (M+1)).1
  change (len p : ℝ)*(M+1)+count p = F (M+1) at hp
  have hmin (q : P) : (len p : ℝ)*(M+1)+count p ≤ (len q : ℝ)*(M+1)+count q := by
    rw [hp]
    exact (hF (M+1)).2 (Set.mem_range_self q)
  have hlen : len p = len p₀ := by
    refine le_antisymm ?_ (h₀ p)
    by_contra! h
    have hg : (len p₀ : ℝ)+1 ≤ len p := by exact_mod_cast (show len p₀+1 ≤ len p by omega)
    have hm : (0 : ℝ) ≤ (M : ℝ)+1 := by positivity
    have hc : (count p₀ : ℝ) ≤ M := by exact_mod_cast hcount p₀
    have hpos : (0 : ℝ) ≤ count p := by positivity
    nlinarith only [hmin p₀, hc, hpos, mul_nonneg (sub_nonneg.mpr hg) hm]
  have hbest (s : ℝ) (hs : (M : ℝ) ≤ s) : F s = (len p : ℝ)*s+count p := by
    apply least_eq _ (hF s) p
    intro q
    rcases eq_or_lt_of_le (h₀ q) with h | h
    · have hq : len p = len q := hlen.trans h
      have h' := hmin q
      rw [hq] at h' ⊢
      linarith only [h']
    · have hg : (len p : ℝ)+1 ≤ len q := by
        exact_mod_cast (show len p+1 ≤ len q by omega)
      have hs' : 0 ≤ s := (by positivity : 0 ≤ (M : ℝ)).trans hs
      have hcp : (count p : ℝ) ≤ M := by exact_mod_cast hcount p
      have hcq : (0 : ℝ) ≤ count q := by positivity
      nlinarith only [hs, hcp, hcq, mul_nonneg (sub_nonneg.mpr hg) hs']
  rw [hbest t ht, hbest M le_rfl, hlen]
  ring

private lemma finite_affine_bounds {I P : Type*} [Finite P] [Nonempty P]
    (states : Finset I) (coeff : I → ℝ) (hcoeff : ∑ i ∈ states, coeff i = 0)
    (M : ℕ) (hM : 0 < M) (len : P → ℕ) (count : I → P → ℕ)
    (hLen : ∀ p : P, len p ≤ M) (hCount : ∀ i p, count i p ≤ M)
    (F : ℝ → I → ℝ) (hF : ∀ t i, IsLeast (Set.range fun p : P => (len p : ℝ)*t+count i p) (F t i))
    (C : ℝ) (hzero : |∑ i ∈ states, coeff i * F 0 i| ≤ C)
    (hcheck : ∀ m n : ℕ, 0 < m → m ≤ M → 0 < n → n ≤ M →
      |∑ i ∈ states, coeff i * F ((m : ℝ)/n) i| ≤ C)
    (t : ℝ) (ht : 0 ≤ t) : |∑ i ∈ states, coeff i * F t i| ≤ C := by
  classical
  let B : Finset ℝ := ((Finset.Icc 0 M).product (Finset.Icc 1 M)).image
    (fun ij => ((ij.1 : ℕ) : ℝ)/(ij.2 : ℝ))
  have one_le_M : 1 ≤ M := by omega
  have memB {m n : ℕ} (hm : m ≤ M) (hn : 0 < n) (hnM : n ≤ M) : (m : ℝ)/n ∈ B := by
    exact Finset.mem_image.mpr ⟨(m,n), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm⟩, Finset.mem_Icc.mpr ⟨by omega, hnM⟩⟩, rfl⟩
  have hm0 : (0 : ℝ) ∈ B := by simpa using memB (Nat.zero_le M) Nat.one_pos one_le_M
  have hmM : (M : ℝ) ∈ B := by simpa using memB (le_refl M) Nat.one_pos one_le_M
  have hnonneg (x : ℝ) (hx : x ∈ B) : 0 ≤ x := by
    rcases Finset.mem_image.mp hx with ⟨⟨m,n⟩, _, rfl⟩
    positivity
  have test (x : ℝ) (hx : x ∈ B) : |∑ i ∈ states, coeff i * F x i| ≤ C := by
    rcases Finset.mem_image.mp hx with ⟨⟨m,n⟩, hmn, rfl⟩
    have hm := Finset.mem_Icc.mp (Finset.mem_product.mp hmn).1
    have hn := Finset.mem_Icc.mp (Finset.mem_product.mp hmn).2
    by_cases h0 : m = 0
    · simpa [h0] using hzero
    · exact hcheck m n (by omega) hm.2 (by omega) hn.2
  by_cases hlarge : (M : ℝ) ≤ t
  · letI := Fintype.ofFinite P
    obtain ⟨p₀, _, hp₀⟩ := Finset.exists_min_image (Finset.univ : Finset P) len Finset.univ_nonempty
    have hshift (i : I) := eventual_slope M len (count i) (hCount i)
      (fun z => F z i) (fun z => hF z i) p₀ (fun p => hp₀ p (Finset.mem_univ _)) hlarge
    simp only [hshift, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hcoeff, zero_mul, add_zero]
    exact test M hmM
  by_cases htB : t ∈ B
  · exact test t htB
  let L := B.filter (· ≤ t)
  let U := B.filter (t ≤ ·)
  have hL : L.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨hm0, ht⟩⟩
  have hU : U.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨hmM, le_of_not_ge hlarge⟩⟩
  let left := L.max' hL
  let right := U.min' hU
  obtain ⟨hlB, hlt⟩ := Finset.mem_filter.mp (Finset.max'_mem L hL)
  obtain ⟨hrB, htr⟩ := Finset.mem_filter.mp (Finset.min'_mem U hU)
  have hl : left < t := lt_of_le_of_ne hlt (fun h => htB (h ▸ hlB))
  have hr : t < right := lt_of_le_of_ne htr (fun h => htB (h.symm ▸ hrB))
  have le_left (x : ℝ) (hx : x ∈ B) (hxt : x ≤ t) : x ≤ left :=
    Finset.le_max' L x (Finset.mem_filter.mpr ⟨hx, hxt⟩)
  have right_le (x : ℝ) (hx : x ∈ B) (htx : t ≤ x) : right ≤ x :=
    Finset.min'_le U x (Finset.mem_filter.mpr ⟨hx, htx⟩)
  have hgapL (m n : ℕ) (_ : 0 < m) (hm : m ≤ M) (hn : 0 < n) (hnM : n ≤ M)
      (hlx : left < (m : ℝ)/n) (hxt : (m : ℝ)/n ≤ t) : False :=
    (not_lt_of_ge (le_left _ (memB hm hn hnM) hxt)) hlx
  have hgapR (m n : ℕ) (_ : 0 < m) (hm : m ≤ M) (hn : 0 < n) (hnM : n ≤ M)
      (htx : t ≤ (m : ℝ)/n) (hxr : (m : ℝ)/n < right) : False :=
    (not_lt_of_ge (right_le _ (memB hm hn hnM) htx)) hxr
  have interpolate (i : I) : (right-left)*F t i = (right-t)*F left i + (t-left)*F right i := by
    obtain ⟨p, hp⟩ := (hF t i).1
    change (len p : ℝ)*t+count i p = F t i at hp
    have hmin (q : P) : (len p : ℝ)*t+count i p ≤ (len q : ℝ)*t+count i q := by
      rw [hp]
      exact (hF t i).2 (Set.mem_range_self q)
    have hleft := least_eq _ (hF left i) p (fun q =>
      transfer_left (hLen q) (hCount i p) (hnonneg _ hlB) hl hgapL (hmin q))
    have hright := least_eq _ (hF right i) p (fun q =>
      transfer_right (hLen p) (hCount i q) (lt_of_le_of_lt (hnonneg _ hlB) hl) hr hgapR (hmin q))
    rw [← hp, hleft, hright]
    ring
  have hsum : (right-left)*(∑ i ∈ states, coeff i * F t i) =
      (right-t)*(∑ i ∈ states, coeff i * F left i) + (t-left)*(∑ i ∈ states, coeff i * F right i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination coeff i * interpolate i
  obtain ⟨hll, hlu⟩ := abs_le.mp (test left hlB)
  obtain ⟨hrl, hru⟩ := abs_le.mp (test right hrB)
  have hpos := sub_pos.mpr (hl.trans hr)
  have hwtL := sub_nonneg.mpr hr.le
  have hwtR := sub_nonneg.mpr hl.le
  apply abs_le.mpr
  constructor
  · by_contra! h
    nlinarith only [hsum, mul_le_mul_of_nonneg_left hll hwtL, mul_le_mul_of_nonneg_left hrl hwtR,
      mul_pos hpos (sub_pos.mpr h)]
  · by_contra! h
    nlinarith only [hsum, mul_le_mul_of_nonneg_left hlu hwtL, mul_le_mul_of_nonneg_left hru hwtR,
      mul_pos hpos (sub_pos.mpr h)]

private lemma sign_sum_zero {E : Type*} (S : Finset E) (hne : S.Nonempty) :
    ∑ T ∈ S.powerset, (-1 : ℝ)^(S.card - T.card) = 0 := by
  classical
  obtain ⟨e, he⟩ := hne
  let A := S.erase e
  have heA : e ∉ A := Finset.notMem_erase _ _
  have hS : insert e A = S := Finset.insert_erase he
  rw [← hS, Finset.sum_powerset_insert heA, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro T hT
  have hsub := Finset.mem_powerset.mp hT
  have hcard := Finset.card_le_card hsub
  have heT : e ∉ T := fun h => heA (hsub h)
  rw [Finset.card_insert_of_notMem heA, Finset.card_insert_of_notMem heT]
  rw [show A.card + 1 - T.card = (A.card - T.card)+1 by omega,
    show A.card + 1 - (T.card+1) = A.card - T.card by omega, pow_succ]
  ring

-- The grid encoding and list encoding come from the parent reduction by Air-crypto.
private lemma grid_injection (d n : ℕ) :
    ∃ f : {x : Fin d → ℤ // ∀ i, (x i).natAbs ≤ 2*n} → (Fin d → Fin (4*n+1)),
      Function.Injective f := by
  let f (x : {x : Fin d → ℤ // ∀ i, (x i).natAbs ≤ 2*n}) (i : Fin d) : Fin (4*n+1) :=
    ⟨(x.val i + 2*(n : ℤ)).toNat, by
      have hx := x.property i
      omega⟩
  refine ⟨f, ?_⟩
  intro x y heq
  apply Subtype.ext
  funext i
  have he := congrArg Fin.val (congrFun heq i)
  have hx := x.property i
  have hy := y.property i
  dsimp [f] at he
  omega

private lemma finite_paths {V : Type*} [Finite V] (good : List V → Prop)
    (hnodup : ∀ p : List V, good p → p.Nodup) : Finite {p : List V // good p} := by
  classical
  letI := Fintype.ofFinite V
  let B := Σ l : Fin (Fintype.card V+1), Fin l.val → V
  let f (p : {p : List V // good p}) : B :=
    ⟨⟨p.val.length, Nat.lt_succ_of_le (hnodup p.val p.property).length_le_card⟩, p.val.get⟩
  apply Finite.of_injective f
  intro p q he
  let decode (a : B) : List V := List.ofFn a.2
  have h := congrArg decode he
  apply Subtype.ext
  change List.ofFn p.val.get = List.ofFn q.val.get at h
  simpa only [List.ofFn_get] using h

/-- Zero low weight, when a route costs only its number of high edges. -/
def H1 : Prop := by
  classical
  exact ∀ d n k : ℕ, 3 ≤ d → 0 < n → 5 ≤ k →
    let V := {z : Fin d → ℤ // ∀ i, (z i).natAbs ≤ 2*n}
    let near (u v : V) := (∑ i : Fin d, (u.val i - v.val i).natAbs) = 1
    ∀ x y : V, x ≠ y → ∀ S : Finset (Sym2 V), S.card = k →
    (∀ e ∈ S, ∃ u v, near u v ∧ e = s(u,v)) → ∀ ω : Sym2 V → Bool,
    |∑ T ∈ S.powerset, (-1 : ℝ)^(S.card - T.card) *
      sInf {c : ℝ | ∃ p : List V, p.head? = some x ∧ p.getLast? = some y ∧ p.Nodup ∧
        p.IsChain near ∧ c = ((p.zip p.tail).filter fun uv =>
          if s(uv.1,uv.2) ∈ S then decide (s(uv.1,uv.2) ∈ T) else ω (s(uv.1,uv.2))).length}| ≤
      ((k-2).choose ((k-1)/2) : ℝ)

/-- In a given box, test only positive ratios whose integer numerator and denominator
are bounded by the number of grid vertices. -/
def H2 : Prop := by
  classical
  exact ∀ d n k : ℕ, 3 ≤ d → 0 < n → 5 ≤ k →
    let V := {z : Fin d → ℤ // ∀ i, (z i).natAbs ≤ 2*n}
    let near (u v : V) := (∑ i : Fin d, (u.val i - v.val i).natAbs) = 1
    ∀ x y : V, x ≠ y → ∀ S : Finset (Sym2 V), S.card = k →
    (∀ e ∈ S, ∃ u v, near u v ∧ e = s(u,v)) → ∀ ω : Sym2 V → Bool,
    ∀ m q : ℕ, 0 < m → m ≤ (4*n+1)^d → 0 < q → q ≤ (4*n+1)^d →
    |∑ T ∈ S.powerset, (-1 : ℝ)^(S.card - T.card) *
      sInf {c : ℝ | ∃ p : List V, p.head? = some x ∧ p.getLast? = some y ∧ p.Nodup ∧
        p.IsChain near ∧ c = ((p.length-1 : ℕ) : ℝ)*((m : ℝ)/q) +
          ((p.zip p.tail).filter fun uv =>
            if s(uv.1,uv.2) ∈ S then decide (s(uv.1,uv.2) ∈ T) else ω (s(uv.1,uv.2))).length}| ≤
      ((k-2).choose ((k-1)/2) : ℝ)

theorem main : H1 → H2 → OMA.R_arxiv_2504_08938_R1.H3 := by
  classical
  intro hzero hcheck d hd k hk a b ha hab _ r hr
  obtain ⟨n,x,y,S,ω,hn,hxy,hS,hgrid,rfl⟩ := hr
  let V := {z : Fin d → ℤ // ∀ i, (z i).natAbs ≤ 2*n}
  let near (u v : V) := (∑ i : Fin d, (u.val i - v.val i).natAbs) = 1
  let good (p : List V) := p.head? = some x ∧ p.getLast? = some y ∧ p.Nodup ∧ p.IsChain near
  let P := {p : List V // good p}
  let M := (4*n+1)^d
  let value (T : Finset (Sym2 V)) (v : Sym2 V) : Bool :=
    if v ∈ S then decide (v ∈ T) else ω v
  let coeff (T : Finset (Sym2 V)) : ℝ := (-1 : ℝ)^(S.card - T.card)
  let raw (T : Finset (Sym2 V)) (p : List V) : ℝ :=
    ((p.zip p.tail).map fun uv => if value T (s(uv.1,uv.2)) then b else a).sum
  let len (p : P) := p.val.length-1
  let count (T : Finset (Sym2 V)) (p : List V) :=
    ((p.zip p.tail).filter fun uv => value T (s(uv.1,uv.2))).length
  let high (T : Finset (Sym2 V)) (p : P) := count T p.val
  let F (t : ℝ) (T : Finset (Sym2 V)) :=
    sInf (Set.range fun p : P => (len p : ℝ)*t+high T p)
  let t := a/(b-a)
  let C : ℝ := ((k-2).choose ((k-1)/2) : ℝ)
  have hg := sub_pos.mpr hab
  have lift (τ : List V → ℝ) :
      {c : ℝ | ∃ p : List V, p.head? = some x ∧ p.getLast? = some y ∧
        p.Nodup ∧ p.IsChain near ∧ c = τ p} = Set.range (fun p : P => τ p.val) := by
    ext c
    constructor
    · rintro ⟨p,hhead,hlast,hnd,hchain,rfl⟩
      exact ⟨⟨p,hhead,hlast,hnd,hchain⟩, rfl⟩
    · rintro ⟨⟨p,hhead,hlast,hnd,hchain⟩,rfl⟩
      exact ⟨p,hhead,hlast,hnd,hchain,rfl⟩
  change |(∑ T ∈ S.powerset, coeff T * sInf {c : ℝ | ∃ p : List V,
    p.head? = some x ∧ p.getLast? = some y ∧ p.Nodup ∧ p.IsChain near ∧ c = raw T p}) / (b-a)| ≤ C
  simp_rw [lift]
  by_cases hP : Nonempty P
  · letI : Nonempty P := hP
    obtain ⟨enc, henc⟩ := grid_injection d n
    letI : Finite V := Finite.of_injective enc henc
    letI : Fintype V := Fintype.ofFinite V
    letI : Finite P := finite_paths good (fun _ hp => hp.2.2.1)
    have hcard : Fintype.card V ≤ M := by
      simpa [M, Fintype.card_fun] using Fintype.card_le_of_injective enc henc
    have hLength (p : P) : p.val.length ≤ M := p.property.2.2.1.length_le_card.trans hcard
    have hLen (p : P) : len p ≤ M := (Nat.sub_le _ _).trans (hLength p)
    have hHigh (T : Finset (Sym2 V)) (p : P) : high T p ≤ M := by
      refine (List.length_filter_le _ _).trans ?_
      rw [List.length_zip]
      exact (min_le_left _ _).trans (hLength p)
    have minF (u : ℝ) (T : Finset (Sym2 V)) :
        IsLeast (Set.range fun p : P => (len p : ℝ)*u+high T p) (F u T) := by
      letI := Fintype.ofFinite P
      let cost (p : P) := (len p : ℝ)*u+high T p
      obtain ⟨p, _, hp⟩ := Finset.exists_min_image (Finset.univ : Finset P) cost Finset.univ_nonempty
      have hmin : IsLeast (Set.range cost) (cost p) := by
        refine ⟨Set.mem_range_self p, ?_⟩
        rintro _ ⟨q,rfl⟩
        exact hp q (Finset.mem_univ _)
      change IsLeast (Set.range cost) (sInf (Set.range cost))
      rw [hmin.csInf_eq]
      exact hmin
    have hzero' : |∑ T ∈ S.powerset, coeff T * F 0 T| ≤ C := by
      have h := hzero d n k hd hn hk x y hxy S hS hgrid ω
      change |∑ T ∈ S.powerset, coeff T * sInf {c : ℝ | ∃ p : List V,
        p.head? = some x ∧ p.getLast? = some y ∧ p.Nodup ∧ p.IsChain near ∧ c = (count T p : ℝ)}| ≤ C at h
      simp_rw [lift] at h
      simpa only [F, high, mul_zero, zero_add] using h
    have hcheck' (m q : ℕ) (hm : 0 < m) (hmM : m ≤ M) (hq : 0 < q) (hqM : q ≤ M) :
        |∑ T ∈ S.powerset, coeff T * F ((m : ℝ)/q) T| ≤ C := by
      have h := hcheck d n k hd hn hk x y hxy S hS hgrid ω m q hm hmM hq hqM
      change |∑ T ∈ S.powerset, coeff T * sInf {c : ℝ | ∃ p : List V,
        p.head? = some x ∧ p.getLast? = some y ∧ p.Nodup ∧ p.IsChain near ∧
        c = ((p.length-1 : ℕ) : ℝ)*((m : ℝ)/q)+count T p}| ≤ C at h
      simp_rw [lift] at h
      exact h
    have hs : S.Nonempty := Finset.card_pos.mp (by omega)
    have hBound := finite_affine_bounds S.powerset coeff (sign_sum_zero S hs)
      M (by dsimp only [M]; positivity) len high hLen hHigh F minF C hzero' hcheck' t
      (div_nonneg ha.le hg.le)
    have hscale : (b-a)*t = a := by
      dsimp only [t]
      rw [mul_comm, div_mul_cancel₀ _ hg.ne']
    have hcost (T : Finset (Sym2 V)) (p : P) :
        raw T p.val = (b-a)*((len p : ℝ)*t+high T p) := by
      have h := OMA.FPPParityModel.exact_count_cost (d := d) (n := n) a b (value T) p.val
      change raw T p.val = a*(len p : ℝ)+(b-a)*(high T p : ℝ) at h
      rw [h]
      linear_combination -(len p : ℝ) * hscale
    have hraw (T : Finset (Sym2 V)) : sInf (Set.range fun p : P => raw T p.val) = (b-a)*F t T := by
      apply IsLeast.csInf_eq
      obtain ⟨p,hp⟩ := (minF t T).1
      refine ⟨⟨p,(hcost T p).trans (congrArg ((b-a)*·) hp)⟩, ?_⟩
      rintro c ⟨q,rfl⟩
      change (b-a)*F t T ≤ raw T q.val
      rw [hcost]
      exact mul_le_mul_of_nonneg_left ((minF t T).2 (Set.mem_range_self q)) hg.le
    simp_rw [hraw]
    rw [Finset.sum_div]
    have hdist : ∑ T ∈ S.powerset, coeff T * ((b-a)*F t T) / (b-a) =
        ∑ T ∈ S.powerset, coeff T * F t T := by
      apply Finset.sum_congr rfl
      intro T _
      field_simp [hg.ne'] <;> ring
    rw [hdist]
    exact hBound
  · have no (τ : List V → ℝ) : Set.range (fun p : P => τ p.val) = ∅ := by
      ext z
      constructor
      · rintro ⟨p,_⟩
        exact (hP ⟨p⟩).elim
      · simp
    simp_rw [no, Real.sInf_empty, mul_zero, Finset.sum_const_zero, zero_div, abs_zero]
    positivity

end OMA.R_arxiv_2504_08938_R1_H3_R1


