import OMAReductions.R_OeisA5258_conjecture_R2_H2_R1

/-!
# Binary Newton polygon obstruction for rational factor degrees

The face-width assembly below adapts @para1lel's Apache-2.0 contribution in
https://github.com/lefttosolve2/open-math-agents/pull/251882
(source blob 2fc8f749076bb7d56cbe12f1316054a579304f36).
We prove its two hypotheses: the product rule by unique minimum terms at
the endpoints, and the supporting-line inequality by induction over binary prefixes.
-/

open Polynomial Finset

namespace AperyBinaryPolygon

private def weight (F : ℚ[X]) (B i : ℕ) : ℤ :=
  (B : ℤ) * padicValRat 2 (F.coeff i) - i

/-- The leftmost and rightmost supported exponents of minimum weight at slope `1/B`. -/
private def Face (F : ℚ[X]) (B l r : ℕ) : Prop :=
  l ≤ r ∧ F.coeff l ≠ 0 ∧ F.coeff r ≠ 0 ∧ weight F B l = weight F B r ∧
    ∀ i, F.coeff i ≠ 0 → weight F B l ≤ weight F B i ∧
      (weight F B i = weight F B l → l ≤ i ∧ i ≤ r)

private noncomputable def series (n : ℕ) (a : ℕ → ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n+1), C (a k : ℚ) * X^k

private theorem face_exists (F : ℚ[X]) (B : ℕ) (hF : F ≠ 0) :
    ∃ l r, Face F B l r := by
  classical
  let S := F.support.image (weight F B)
  have hS : S.Nonempty := (support_nonempty.mpr hF).image _
  let m := S.min' hS
  let T := F.support.filter (fun i => weight F B i = m)
  have hT : T.Nonempty := by
    obtain ⟨i, hi, ei⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, ei⟩⟩
  let l := T.min' hT
  let r := T.max' hT
  have hl := Finset.mem_filter.mp (Finset.min'_mem T hT)
  have hr := Finset.mem_filter.mp (Finset.max'_mem T hT)
  refine ⟨l, r, Finset.le_max' _ _ (Finset.min'_mem T hT), mem_support_iff.mp hl.1,
    mem_support_iff.mp hr.1, hl.2.trans hr.2.symm, ?_⟩
  intro i hi
  rw [hl.2]
  refine ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_support_iff.mpr hi)), ?_⟩
  intro e
  have hiT : i ∈ T := Finset.mem_filter.mpr ⟨mem_support_iff.mpr hi, e⟩
  exact ⟨Finset.min'_le _ _ hiT, Finset.le_max' _ _ hiT⟩

private theorem Face.endpoints {F B l r s t} (h : Face F B l r) (h' : Face F B s t) :
    l = s ∧ r = t := by
  obtain ⟨_, hl, hr, eq, low⟩ := h
  obtain ⟨_, hs, ht, eq', low'⟩ := h'
  have same := le_antisymm (low s hs).1 (low' l hl).1
  exact ⟨le_antisymm ((low s hs).2 same.symm).1 ((low' l hl).2 same).1,
    le_antisymm ((low' r hr).2 (eq.symm.trans same)).2 ((low t ht).2 (eq'.symm.trans same.symm)).2⟩

private theorem Face.dvd_width {F B l r} (h : Face F B l r) : B ∣ r-l := by
  obtain ⟨hle, _, _, eq, _⟩ := h
  unfold weight at eq
  apply Int.natCast_dvd_natCast.mp
  refine ⟨padicValRat 2 (F.coeff r) - padicValRat 2 (F.coeff l), ?_⟩
  rw [Int.natCast_sub hle, mul_sub]
  linarith

private theorem Face.ordered {F B C l r s t} (hc : B < C)
    (h : Face F B l r) (h' : Face F C s t) : t ≤ l := by
  obtain ⟨_, hl, _, _, low⟩ := h
  obtain ⟨_, _, ht, eq, low'⟩ := h'
  have a := (low t ht).1
  have b := (low' l hl).1
  rw [eq] at b
  unfold weight at a b
  by_contra! contra
  have dt : (0 : ℤ) < (t : ℤ) - l := by exact sub_pos.mpr (by exact_mod_cast contra)
  let d := padicValRat 2 (F.coeff t) - padicValRat 2 (F.coeff l)
  have A : (t : ℤ) - l ≤ B * d := by
    dsimp [d]
    rw [mul_sub]
    linarith
  have Z : (C : ℤ) * d ≤ (t : ℤ) - l := by
    dsimp [d]
    rw [mul_sub]
    linarith
  have dp : 0 < d := by
    by_contra! hd
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg B) hd)) (dt.trans_le A)
  exact (not_lt_of_ge (Z.trans A)) (mul_lt_mul_of_pos_right (by exact_mod_cast hc) dp)

private theorem Face.bounds {F B l r} (h : Face F B l r) : l ≤ r ∧ r ≤ F.natDegree :=
  ⟨h.1, le_natDegree_of_ne_zero h.2.2.1⟩

private theorem sum_width_le (L : List ℕ) (l r : ℕ → ℕ) (D : ℕ)
    (sorted : L.Pairwise (· < ·)) (bounds : ∀ e ∈ L, l e ≤ r e ∧ r e ≤ D)
    (ordered : ∀ e ∈ L, ∀ f ∈ L, e < f → r f ≤ l e) :
    (L.map (fun e => r e-l e)).sum ≤ D := by
  induction L generalizing D with
  | nil => simp
  | cons e L ih =>
    rw [List.pairwise_cons] at sorted
    have tail := ih (l e) sorted.2
      (fun f hf => ⟨(bounds f (List.mem_cons_of_mem _ hf)).1,
        ordered e (by simp) f (List.mem_cons_of_mem _ hf) (sorted.1 f hf)⟩)
      (fun f hf j hj => ordered f (List.mem_cons_of_mem _ hf) j (List.mem_cons_of_mem _ hj))
    obtain ⟨he, hr⟩ := bounds e (by simp)
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem binary_widths (L : List ℕ) (w : ℕ → ℕ)
    (h : ∀ e ∈ L, w e = 0 ∨ w e = 2^e) :
    (L.map w).sum = ((L.filter (fun e => decide (w e = 2^e))).map (fun e => 2^e)).sum := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    specialize ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    obtain hz | hp := h e (by simp)
    · have ne : w e ≠ 2^e := by rw [hz]; positivity
      have skip : ¬ decide (w e = 2^e) = true := by simpa using ne
      rw [List.filter_cons, if_neg skip]
      simpa [hz] using ih
    · simp [hp, ih]

private theorem sum_add_terms (L : List ℕ) (f g : ℕ → ℕ) :
    (L.map f).sum + (L.map g).sum = (L.map (fun e => f e + g e)).sum := by
  induction L with
  | nil => rfl
  | cons e L ih => simp only [List.map_cons, List.sum_cons] at *; omega

private theorem series_coeff {n : ℕ} {a : ℕ → ℕ} {k : ℕ} (hk : k ≤ n) :
    (series n a).coeff k = (a k : ℚ) := by
  unfold series
  classical
  rw [finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem series_degree (n : ℕ) (a : ℕ → ℕ) (ha : ∀ k ≤ n, 0 < a k) :
    (series n a).natDegree = n := by
  apply le_antisymm
  · unfold series
    exact natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hk; omega)
  · exact le_natDegree_of_ne_zero (by rw [series_coeff (le_refl n)]; exact_mod_cast (ha n le_rfl).ne')

/-- At every positive reciprocal integer slope, the two extremal exponents add under multiplication. -/
def H1 : Prop :=
  ∀ (F G : ℚ[X]) (B : ℕ) (l r s t : ℕ), 0 < B →
    Face F B l r → Face G B s t → Face (F * G) B (l+s) (r+t)

/-- At a slope associated to a set bit, the coefficient bounds expose that binary segment. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ), (∀ k ≤ n, 0 < a k) →
    (∀ e h m : ℕ, n = 2 ^ (e + 1) * h + m → 2 ^ e ≤ m → m < 2 * 2 ^ e →
      let A := 2 ^ (e + 1) * h
      let B := 2 ^ e
      let s := (Nat.digits 2 h).sum
      (a A).factorization 2 = s ∧ (a (A+B)).factorization 2 = s+1 ∧
        ∀ t : ℕ, 0 < t → t < B → B * s + t < B * (a (A+t)).factorization 2) →
    ∀ e ∈ n.bitIndices,
      let A := 2 ^ (e+1) * (n / 2 ^ (e+1))
      Face (series n a) (2^e) A (A+2^e)

theorem main : H1 → H2 → OMA.R_OeisA5258_conjecture_R2_H2_R1.H1 := by
  classical
  intro product faces n a ha hsv G hG
  change G ∣ series n a at hG
  obtain ⟨K, factored⟩ := hG
  have hnz : series n a ≠ 0 := by
    intro e
    have ce := series_coeff (n := n) (a := a) (k := n) le_rfl
    rw [e, coeff_zero] at ce
    exact (ha n le_rfl).ne' (by exact_mod_cast ce.symm)
  have gne : G ≠ 0 := fun e => hnz (by simp [factored, e])
  have kne : K ≠ 0 := fun e => hnz (by simp [factored, e])
  choose l r fl using fun e : ℕ => face_exists G (2^e) gne
  choose s t fr using fun e : ℕ => face_exists K (2^e) kne
  let w (e : ℕ) := r e - l e
  let v (e : ℕ) := t e - s e
  let L := n.bitIndices
  have ls : L.Pairwise (· < ·) := Nat.bitIndices_sorted.pairwise
  have widths (e : ℕ) (he : e ∈ L) : w e + v e = 2^e := by
    obtain ⟨left, right⟩ := (factored ▸ faces n a ha hsv e he).endpoints
      (product G K _ _ _ _ _ (by positivity) (fl e) (fr e))
    have hg := (fl e).1
    have hk := (fr e).1
    dsimp [w, v]
    omega
  have ws : (L.map w).sum ≤ G.natDegree := by
    exact sum_width_le L l r _ ls (fun e _ => (fl e).bounds) (fun e _ f _ ef =>
      (fl e).ordered (pow_lt_pow_right₀ (by decide) ef) (fl f))
  have vs : (L.map v).sum ≤ K.natDegree := by
    exact sum_width_le L s t _ ls (fun e _ => (fr e).bounds) (fun e _ f _ ef =>
      (fr e).ordered (pow_lt_pow_right₀ (by decide) ef) (fr f))
  have degreeSum : G.natDegree + K.natDegree = n := by
    rw [← natDegree_mul gne kne, ← factored, series_degree n a ha]
  have total : (L.map w).sum + (L.map v).sum = n := by
    rw [sum_add_terms, List.map_congr_left widths]
    exact Nat.sum_map_two_pow_bitIndices _
  have deg : (L.map w).sum = G.natDegree := by omega
  have w01 (e : ℕ) (he : e ∈ L) : w e = 0 ∨ w e = 2^e := by
    obtain ⟨m, hm⟩ := (fl e).dvd_width
    have hwle : w e ≤ 2^e := by have := widths e he; omega
    change w e = 2^e * m at hm
    by_cases hz : m = 0
    · left; simp [hm, hz]
    · right
      apply le_antisymm hwle
      rw [hm]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)
  have sortedFiltered : (L.filter (fun e => decide (w e = 2^e))).SortedLT :=
    List.sortedLT_iff_pairwise.mpr (ls.filter _)
  have bits : G.natDegree.bitIndices = L.filter (fun e => decide (w e = 2^e)) := by
    rw [← deg, binary_widths L w w01, Nat.bitIndices_sum_map_two_pow sortedFiltered]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land]
  by_cases hi : G.natDegree.testBit i
  · have mem : i ∈ G.natDegree.bitIndices := Nat.mem_bitIndices.mpr hi
    rw [bits] at mem
    have bitn : n.testBit i := Nat.mem_bitIndices.mp (List.mem_of_mem_filter mem)
    simp [hi, bitn]
  · simp [hi]

private theorem exists_low {α : Type*} (S : Finset α) (f : α → ℚ)
    (hn : (∑ i ∈ S, f i) ≠ 0) : ∃ j ∈ S, f j ≠ 0 ∧
      padicValRat 2 (f j) ≤ padicValRat 2 (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert i S hi ih =>
    rw [sum_insert hi] at hn ⊢
    by_cases h : f i=0
    · obtain ⟨j,hj,h0,hv⟩ := ih (by simpa [h] using hn)
      exact ⟨j,mem_insert_of_mem hj,h0,by simpa [h] using hv⟩
    by_cases hs : (∑ j ∈ S, f j)=0
    · exact ⟨i,mem_insert_self ..,h,by simp [hs]⟩
    obtain ⟨j,hj,h0,hv⟩ := ih hs
    have v := padicValRat.min_le_padicValRat_add (p:=2) hn
    rcases le_total (padicValRat 2 (f i)) (padicValRat 2 (∑ j ∈ S, f j)) with w|w
    · exact ⟨i,mem_insert_self ..,h,by simpa [min_eq_left w] using v⟩
    · exact ⟨j,mem_insert_of_mem hj,h0,hv.trans (by simpa [min_eq_right w] using v)⟩

private theorem unique_low {α : Type*} (S : Finset α) (f : α → ℚ) (i : α)
    (hi : i ∈ S) (hn : f i ≠ 0)
    (uniq : ∀ j ∈ S, j ≠ i → f j ≠ 0 → padicValRat 2 (f i) < padicValRat 2 (f j)) :
    (∑ j ∈ S, f j) ≠ 0 ∧ padicValRat 2 (∑ j ∈ S, f j) = padicValRat 2 (f i) := by
  classical
  rw [← add_sum_erase S f hi]
  let z := ∑ j ∈ S.erase i, f j
  by_cases hz : z=0
  · change f i+z ≠ 0 ∧ padicValRat 2 (f i+z) = _
    simpa [hz] using hn
  obtain ⟨j,hj,hj0,hjv⟩ := exists_low (S.erase i) f hz
  have lt := (uniq j (mem_of_mem_erase hj) (ne_of_mem_erase hj) hj0).trans_le hjv
  change padicValRat 2 (f i) < padicValRat 2 z at lt
  have nz : f i+z ≠ 0 := by
    intro e
    have eq : f i = -z := by linarith
    simp [eq] at lt
  exact ⟨nz,(padicValRat.add_eq_min nz hn hz lt.ne).trans (min_eq_left lt.le)⟩

private theorem face_product {F G : ℚ[X]} {B l r s t : ℕ} (hB : 0 < B)
    (hf : Face F B l r) (hg : Face G B s t) : Face (F*G) B (l+s) (r+t) := by
  classical
  obtain ⟨hlr,fl,fr,fv,fmin⟩ := hf
  obtain ⟨hst,gs,gt,gv,gmin⟩ := hg
  let term := fun p : ℕ × ℕ => F.coeff p.1 * G.coeff p.2
  let W := weight F B l + weight G B s
  have algebra (i j : ℕ) (fi : F.coeff i ≠ 0) (gj : G.coeff j ≠ 0) :
      (B : ℤ)*padicValRat 2 (term (i,j)) - (i+j : ℕ) = weight F B i + weight G B j := by
    simp only [term,weight,padicValRat.mul fi gj,Nat.cast_add];ring
  have bounds {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ antidiagonal k) (hn : term p ≠ 0) :
      W ≤ (B : ℤ)*padicValRat 2 (term p)-k ∧
      ((B : ℤ)*padicValRat 2 (term p)-k=W → l ≤ p.1 ∧ p.1 ≤ r ∧ s ≤ p.2 ∧ p.2 ≤ t) := by
    obtain ⟨i,j⟩ := p
    have hk : i+j=k := by simpa using hp
    have fi : F.coeff i ≠ 0 := left_ne_zero_of_mul hn
    have gj : G.coeff j ≠ 0 := right_ne_zero_of_mul hn
    rw [← hk, algebra i j fi gj]
    obtain ⟨af,bf⟩ := fmin i fi
    obtain ⟨ag,bg⟩ := gmin j gj
    refine ⟨add_le_add af ag,?_⟩
    intro eq
    dsimp only [W] at eq
    exact ⟨(bf (by omega)).1,(bf (by omega)).2,bg (by omega)⟩
  have endpoint (i j : ℕ) (hi : F.coeff i ≠ 0) (hj : G.coeff j ≠ 0)
      (same : weight F B i + weight G B j = W)
      (extreme : (i=l ∧ j=s) ∨ (i=r ∧ j=t)) :
      (F*G).coeff (i+j) ≠ 0 ∧ weight (F*G) B (i+j)=W := by
    have nz : term (i,j) ≠ 0 := mul_ne_zero hi hj
    have wt := (algebra i j hi hj).trans same
    have uniq (p : ℕ × ℕ) (hp : p ∈ antidiagonal (i+j)) (hn : p ≠ (i,j)) (hp0 : term p ≠ 0) :
        padicValRat 2 (term (i,j)) < padicValRat 2 (term p) := by
      obtain ⟨lo,eq⟩ := bounds hp hp0
      have hs' : p.1+p.2=i+j := by simpa using hp
      have diff : (B : ℤ)*padicValRat 2 (term (i,j)) < B*padicValRat 2 (term p) := by
        by_contra! bad
        obtain ⟨h1,h2,h3,h4⟩ := eq (by omega)
        apply hn
        rcases extreme with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact Prod.ext (by omega) (by omega)
      exact lt_of_mul_lt_mul_left diff (by positivity)
    have ⟨h0,v⟩ := unique_low (antidiagonal (i+j)) term (i,j) (by simp) nz uniq
    change (F*G).coeff (i+j) ≠ 0 ∧ (B:ℤ)*padicValRat 2 ((F*G).coeff (i+j))-(i+j:ℕ)=W
    rw [Polynomial.coeff_mul]
    exact ⟨h0,by change (B:ℤ)*padicValRat 2 (∑ p ∈ antidiagonal (i+j),term p)-(i+j:ℕ)=W;rw [v]; exact wt⟩
  obtain ⟨left0,leftEq⟩ := endpoint l s fl gs rfl (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨right0,rightEq⟩ := endpoint r t fr gt (by rw [← fv,← gv]) (Or.inr ⟨rfl,rfl⟩)
  refine ⟨by omega,left0,right0,leftEq.trans rightEq.symm,?_⟩
  intro k hk
  rw [leftEq]
  have hsum : (∑ p ∈ antidiagonal k,term p) ≠ 0 := by simpa only [Polynomial.coeff_mul,term] using hk
  obtain ⟨p,hp,nz,vl⟩ := exists_low _ _ hsum
  have vl' : padicValRat 2 (term p) ≤ padicValRat 2 ((F*G).coeff k) := by simpa only [Polynomial.coeff_mul,term] using vl
  obtain ⟨low,eq⟩ := bounds hp nz
  have vm := mul_le_mul_of_nonneg_left vl' (by positivity : 0 ≤ (B:ℤ))
  unfold weight
  refine ⟨by omega,fun h => ?_⟩
  obtain ⟨_,_,_,_⟩ := eq (by omega)
  have := by simpa using hp
  omega


private def prefixN (n e : ℕ) := 2^e * (n/2^e)

private theorem prefix_le (n e : ℕ) : prefixN n e ≤ n := Nat.mul_div_le _ _

private theorem prefix_next (n e : ℕ) :
    prefixN n e = prefixN n (e+1) + (if n.testBit e then 2^e else 0) := by
  let q := n/2^e
  have hd : n/2^(e+1)=q/2 := by simp [q,Nat.div_div_eq_div_mul,pow_succ]
  have hh := Nat.mod_add_div q 2
  have bit := @Nat.testBit_eq_decide_div_mod_eq e n
  change n.testBit e = decide (q%2=1) at bit
  unfold prefixN
  rw [hd, bit, pow_succ]
  change 2^e*q = 2^e*2*(q/2) + _
  by_cases h : q%2=1
  · simp only [h,decide_true,if_true]
    calc _ = 2^e*(1+2*(q/2)) := congrArg _ (by omega : q=1+2*(q/2))
         _ = _ := by ring
  · simp only [h,decide_false,Bool.false_eq_true,if_false,add_zero]
    calc _ = 2^e*(2*(q/2)) := congrArg _ (by omega : q=2*(q/2))
         _ = _ := by ring

private def SegmentData (n : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ e, n.testBit e → let L := prefixN n (e+1); let R := prefixN n e
    v R = v L + 1 ∧ ∀ k, L < k → k ≤ R → v L < v k

private theorem extract_segments (n : ℕ) (a : ℕ → ℕ)
    (info : ∀ e h m : ℕ, n = 2^(e+1)*h+m → 2^e ≤ m → m < 2*2^e →
      let A := 2^(e+1)*h
      let B := 2^e
      let s := (Nat.digits 2 h).sum
      (a A).factorization 2 = s ∧ (a (A+B)).factorization 2 = s+1 ∧
        ∀ t : ℕ, 0 < t → t < B → B*s+t < B*(a (A+t)).factorization 2) :
    SegmentData n (fun k => (a k).factorization 2) := by
  intro e bit
  have edge := prefix_next n e
  simp only [bit,if_true] at edge
  let m := n%2^(e+1)
  have hn : n=prefixN n (e+1)+m := (Nat.div_add_mod ..).symm
  have hr := prefix_le n e
  obtain ⟨left,right,inside⟩ := info e (n/2^(e+1)) m hn (by omega)
    (by dsimp [m]; rw [mul_comm 2, ← pow_succ]; exact Nat.mod_lt _ (by positivity))
  change (a (prefixN n (e+1))).factorization 2 = _ at left
  change (a (prefixN n (e+1)+2^e)).factorization 2 = _ at right
  dsimp only
  refine ⟨by rw [edge]; omega,?_⟩
  intro k hk hk'
  by_cases endp : k=prefixN n e
  · rw [endp,edge]; omega
  let t := k - prefixN n (e+1)
  have ht : prefixN n (e+1)+t=k := by dsimp [t];omega
  have hi := inside t (by dsimp [t];omega) (by omega)
  change 2^e * _ + t < 2^e * (a (prefixN n (e+1)+t)).factorization 2 at hi
  rw [ht,← left] at hi
  exact lt_of_mul_lt_mul_left (by omega : 2^e*(a (prefixN n (e+1))).factorization 2 <
      2^e*(a k).factorization 2) (by positivity)

private def height (v : ℕ → ℕ) (B i : ℕ) : ℤ := (B:ℤ)*(v i:ℤ)-i

/-- All points before a vertex reached using longer binary edges have strictly greater weight. -/
private theorem before_vertex {n e d : ℕ} {v : ℕ → ℕ} (data : SegmentData n v)
    (hd : e < d) (hdn : d ≤ n+1) :
    ∀ k < prefixN n d, height v (2^e) (prefixN n d) < height v (2^e) k := by
  revert hd
  induction hdn using Nat.decreasingInduction with
  | self =>
    have h : prefixN n (n+1)=0 := by
      simp [prefixN,Nat.div_eq_of_lt (show n < 2^(n+1) by
        exact (Nat.lt_succ_self n).trans (Nat.lt_two_pow_self (n := n+1)))]
    simp [h]
  | of_succ d hdn ih =>
    intro hed k hk
    have prior := ih (by omega : e < d+1)
    have edge := prefix_next n d
    by_cases bit : n.testBit d
    · simp only [bit,if_true] at edge
      obtain ⟨step,above⟩ := data d bit
      have wide : 2^e < 2^d := Nat.pow_lt_pow_right (by decide) hed
      let R := prefixN n d
      let L := prefixN n (d+1)
      change v R = v L+1 at step
      change R = L+2^d at edge
      have down : height v (2^e) R < height v (2^e) L := by
        unfold height; rw [step,edge]; push_cast; nlinarith
      rcases lt_trichotomy k L with h|h|h
      · exact down.trans (prior k h)
      · simpa [h] using down
      · have ge : v R ≤ v k := by
          rw [step]
          exact above k h hk.le
        have mul := Nat.mul_le_mul_left (2^e) ge
        unfold height; change (2^e:ℤ)*v R-R < (2^e:ℤ)*v k-k
        have mv : (2^e:ℤ)*v R ≤ (2^e:ℤ)*v k := by exact_mod_cast mul
        change k < R at hk
        omega
    · simp only [Bool.not_eq_true] at bit
      simp only [bit, Bool.false_eq_true,if_false,add_zero] at edge
      rw [edge];exact prior k (edge ▸ hk)

private theorem after_vertex {n e : ℕ} {v : ℕ → ℕ} (data : SegmentData n v) :
    ∀ d ≤ e, height v (2^e) (prefixN n e) ≤ height v (2^e) (prefixN n d) ∧
      ∀ k, prefixN n e < k → k ≤ prefixN n d →
        height v (2^e) (prefixN n e) < height v (2^e) k := by
  intro d hd
  induction hd using Nat.decreasingInduction with
  | self => exact ⟨le_rfl,fun _ h h' => (h.not_ge h').elim⟩
  | of_succ d hd ih =>
    have edge := prefix_next n d
    by_cases bit : n.testBit d
    · simp only [bit,if_true] at edge
      obtain ⟨step,above⟩ := data d bit
      have narrow : 2^d < 2^e := Nat.pow_lt_pow_right (by decide) hd
      have up (k : ℕ) (hk0 : prefixN n (d+1)<k) (hk : k ≤ prefixN n d) :
          height v (2^e) (prefixN n (d+1)) < height v (2^e) k := by
        have vv : v (prefixN n (d+1))+1 ≤ v k := above k hk0 hk
        have mv := Nat.mul_le_mul_left (2^e) vv
        rw [Nat.mul_add,Nat.mul_one] at mv
        have mi : (2^e:ℤ)*v (prefixN n (d+1)) + 2^e ≤ (2^e:ℤ)*v k := by exact_mod_cast mv
        have ni : (2^d:ℤ) < 2^e := by exact_mod_cast narrow
        have ei : (prefixN n d:ℤ) = (prefixN n (d+1):ℤ) + 2^d := by exact_mod_cast edge
        unfold height
        push_cast
        omega
      refine ⟨ih.1.trans (up _ (by rw [edge]; exact Nat.lt_add_of_pos_right (by positivity)) le_rfl).le,?_⟩
      intro k ha hb
      by_cases h : k ≤ prefixN n (d+1)
      · exact ih.2 _ ha h
      · exact ih.1.trans_lt (up _ (by omega) hb)
    · simp only [Bool.not_eq_true] at bit
      simpa [edge,bit] using ih

private theorem series_faces : H2 := by
  intro n a ha info e he
  let v (k : ℕ) := (a k).factorization 2
  let L := prefixN n (e+1)
  let R := prefixN n e
  let B := 2^e
  have data : SegmentData n v := extract_segments n a info
  have bit := Nat.mem_bitIndices.mp he
  have edge : R = L+B := by simpa [R,L,B,bit] using prefix_next n e
  have rn : R ≤ n := prefix_le n e
  have ln : L ≤ n := prefix_le n (e+1)
  have step : v R = v L + 1 := (data e bit).1
  have bp : 0 < B := pow_pos (by decide) _
  have eqw (k : ℕ) (hk : k ≤ n) : weight (series n a) B k = height v B k := by
    simp only [weight,height,series_coeff hk,padicValRat.of_nat,
      padicValNat_def (ha k hk).ne', Nat.multiplicity_eq_factorization Nat.prime_two (ha k hk).ne',v]
  have flat : height v B L = height v B R := by
    unfold height
    rw [step,edge]
    push_cast
    ring
  have early := before_vertex (e := e) (d := e+1) data (by omega)
    (by have h := Nat.two_pow_le_of_mem_bitIndices he
        have h' : e < 2^e := Nat.lt_two_pow_self
        omega)
  have late := (after_vertex (e := e) data 0 (Nat.zero_le _)).2
  have strong (k : ℕ) (hk : k ≤ n) (hl : k ≠ L) (hr : k ≠ R) : height v B L < height v B k := by
    rcases lt_or_gt_of_ne hl with h | h
    · exact early k h
    rcases lt_or_gt_of_ne hr with j | j
    · have above : v R ≤ v k := by rw [step]; exact (data e bit).2 k h j.le
      have mv : (B:ℤ)*(v R:ℤ) ≤ (B:ℤ)*(v k:ℤ) := by exact_mod_cast Nat.mul_le_mul_left B above
      rw [flat]; unfold height; omega
    · rw [flat]
      exact late k j (by simpa [prefixN] using hk)
  change Face (series n a) B L (L+B)
  rw [← edge]
  have nonzero (k : ℕ) (hk : k ≤ n) : (series n a).coeff k ≠ 0 := by
    rw [series_coeff hk]; exact_mod_cast (ha k hk).ne'
  refine ⟨by omega, nonzero L ln,nonzero R rn, (eqw L ln).trans (flat.trans (eqw R rn).symm),?_⟩
  intro k h
  have kn := Polynomial.le_natDegree_of_ne_zero h
  rw [series_degree n a ha] at kn
  rw [eqw L ln,eqw k kn]
  by_cases hl : k=L
  · subst k; exact ⟨le_rfl,fun _ => ⟨le_rfl,by omega⟩⟩
  by_cases hr : k=R
  · subst k; exact ⟨flat.le,fun _ => ⟨by omega,le_rfl⟩⟩
  have hs := strong k kn hl hr
  exact ⟨hs.le,fun h => (hs.ne h.symm).elim⟩

end AperyBinaryPolygon

theorem OMA.solution : OMA.R_OeisA5258_conjecture_R2_H2_R1.H1 :=
  AperyBinaryPolygon.main (fun _ _ _ _ _ _ _ h f g => AperyBinaryPolygon.face_product h f g)
    AperyBinaryPolygon.series_faces
