import OMAReductions.R_oeis_a288992_R1_H2_R1

/-!
# Alternating ranks of short return blocks in Kimberling's fixed word

Credit: @PythonProgrammer77. With one ranks indexed from zero, the only possible
gaps are 3, 4 and 7. A seven-gap and a four-gap starting at an odd position give
the only forcing terms in the signed spatial count. The exact identity at cuts
with distance at most sixteen is proved in rank_certificate below.

Prior work: @holoiii reduced the density question to parity discrepancy.
@strantalis supplied finite-depth bounds. Desk note 1892001 analyzed a signed
transform on the four-gap relaxation. The word lemmas credited below come from
@retiredrats, @ptc-prover-bot and the earlier A288992.R2 contributors.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2a40dcd35a3f87a7dfb8882f5041833dddd0c8dc/proofs/oeis-a288992.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @retiredrats
-- Clark Kimberling's pair substitution. The word stability and growth lemmas
-- below are from the merged A288992.R2 reduction (including the word lemmas
-- adapted there from @ptc-prover-bot, PR 149395).
namespace KimberlingDecode
open OMA.S_oeis_a288992
theorem step_cons (a b : ℕ) (t : List ℕ) : step (a :: b :: t) = step [a,b] ++ step t := by
  simp [step]

theorem blk_cases (a b : ℕ) :
    step [a,b] = [0, 0, 1, 0] ∨ step [a,b] = [0, 0, 1] ∨ step [a,b] = [0, 0, 0] ∨ step [a,b] = [] := by
  simp only [step, List.append_nil]
  split_ifs <;> simp

theorem good_of_small (l : List ℕ) (hl : l.length ≤ 4)
    (h : ∀ i, i < 4 → l.getD i 0 ≤ 1 ∧ (l.getD i 0 = 1 → l.getD (i + 1) 0 = 0)) : (∀ i : ℕ, l.getD i 0 ≤ 1 ∧ (l.getD i 0 = 1 → l.getD (i+1) 0 = 0)) := by
  intro i
  rcases Nat.lt_or_ge i 4 with hi | hi
  · exact h i hi
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

theorem good_blk (a b : ℕ) : (∀ i : ℕ, (step [a,b]).getD i 0 ≤ 1 ∧ ((step [a,b]).getD i 0 = 1 → (step [a,b]).getD (i+1) 0 = 0)) := by
  rcases blk_cases a b with h | h | h | h <;> rw [h] <;>
    refine good_of_small _ (by simp) (fun i hi => ?_) <;> interval_cases i <;> simp

theorem good_append {B s : List ℕ}
    (hB : ∀ i : ℕ, B.getD i 0 ≤ 1 ∧ (B.getD i 0 = 1 → B.getD (i+1) 0 = 0))
    (hs : ∀ i : ℕ, s.getD i 0 ≤ 1 ∧ (s.getD i 0 = 1 → s.getD (i+1) 0 = 0))
    (h0 : s.getD 0 0 = 0) :
    (∀ i : ℕ, (B ++ s).getD i 0 ≤ 1 ∧ ((B ++ s).getD i 0 = 1 → (B ++ s).getD (i+1) 0 = 0)) := by
  intro i
  rcases Nat.lt_or_ge i B.length with hi | hi
  · rw [List.getD_append _ _ _ _ hi]
    refine ⟨(hB i).1, fun h1 => ?_⟩
    rcases Nat.lt_or_ge (i + 1) B.length with hj | hj
    · rw [List.getD_append _ _ _ _ hj]
      exact (hB i).2 h1
    · rw [List.getD_append_right _ _ _ _ hj, show i + 1 - B.length = 0 by omega]
      exact h0
  · rw [List.getD_append_right _ _ _ _ hi, List.getD_append_right _ _ _ _ (by omega),
      show i + 1 - B.length = i - B.length + 1 by omega]
    exact hs (i - B.length)

theorem blk_head (a b : ℕ) (s : List ℕ) (h0 : s.getD 0 0 = 0) : (step [a,b] ++ s).getD 0 0 = 0 := by
  rcases blk_cases a b with h | h | h | h <;> rw [h] <;> first | rfl | (rw [List.nil_append]; exact h0)

theorem step_head : ∀ t : List ℕ, (step t).getD 0 0 = 0
  | a :: b :: t => by rw [step_cons]; exact blk_head a b _ (step_head t)
  | [] => by simp [step]
  | [_] => by simp [step]

theorem good_step : ∀ t : List ℕ, (∀ i : ℕ, (step t).getD i 0 ≤ 1 ∧ ((step t).getD i 0 = 1 → (step t).getD (i+1) 0 = 0))
  | a :: b :: t => by
      rw [step_cons]
      exact good_append (good_blk a b) (good_step t) (step_head t)
  | [] => by
      intro i
      simp [step]
  | [_] => by
      intro i
      simp [step]

/-! ## Prefix stability of the iterates -/

theorem step_prefix : ∀ u r : List ℕ, step u <+: step (u ++ r)
  | a :: b :: t, r => by
      rw [List.cons_append, List.cons_append, step_cons a b t, step_cons a b (t ++ r)]
      exact (List.prefix_append_right_inj _).mpr (step_prefix t r)
  | [], r => by simp [step]
  | [_], r => by simp [step]

theorem iter_prefix_succ (j : ℕ) : step^[j] [0, 0] <+: step^[j + 1] [0, 0] := by
  induction j with
  | zero => exact ⟨[1, 0], rfl⟩
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (n := j + 1), ← hr]
    exact step_prefix _ r

theorem getD_of_prefix {u v : List ℕ} (h : u <+: v) {i : ℕ} (hi : i < u.length) :
    v.getD i 0 = u.getD i 0 := by
  obtain ⟨r, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

/-! ## Consequences for A288991 -/

theorem A_le_one (k : ℕ) : A288991 k ≤ 1 := by
  unfold A288991
  rw [Function.iterate_succ_apply']
  exact (good_step _ (k - 1)).1

theorem no_two_ones {k : ℕ} (hk : 1 ≤ k) (h1 : A288991 k = 1) : A288991 (k + 1) = 0 := by
  unfold A288991 at h1 ⊢
  set U := step^[k + 2] [0, 0] with hU
  have hpre : U <+: step^[k + 1 + 2] [0, 0] := iter_prefix_succ (k + 2)
  have hlen : k - 1 < U.length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by omega)] at h1
    omega
  have hL : (step^[k + 1 + 2] [0, 0]).getD (k - 1) 0 = 1 := by rw [getD_of_prefix hpre hlen, h1]
  rw [show k + 1 - 1 = k - 1 + 1 by omega]
  rw [show k + 1 + 2 = (k + 2) + 1 by omega, Function.iterate_succ_apply'] at hL ⊢
  exact (good_step _ (k - 1)).2 hL
private lemma len_step (w : List ℕ) (hg : (∀ i : ℕ, w.getD i 0 ≤ 1 ∧ (w.getD i 0 = 1 → w.getD (i+1) 0 = 0))) :
    3 * (w.length / 2) ≤ (step w).length := by
  match w with
  | [] => simp
  | [x] => simp [step]
  | x :: y :: t =>
    have hx := (hg 0).1
    have hy := (hg 1).1
    have hxy := (hg 0).2
    simp at hx hy hxy
    have gt : (∀ i : ℕ, t.getD i 0 ≤ 1 ∧ (t.getD i 0 = 1 → t.getD (i+1) 0 = 0)) := by
      intro i
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, List.getD] using hg (i+2)
    have ih := len_step t gt
    have hb : 3 ≤ (step [x,y]).length := by
      interval_cases x <;> interval_cases y <;> simp_all [step]
    rw [step_cons, List.length_append]
    simp only [List.length_cons]
    omega

private lemma word_good (t : ℕ) : (∀ i : ℕ, (step^[t] [0,0]).getD i 0 ≤ 1 ∧ ((step^[t] [0,0]).getD i 0 = 1 → (step^[t] [0,0]).getD (i+1) 0 = 0)) := by
  cases t with
  | zero =>
    apply good_of_small _ (by simp)
    intro i hi
    interval_cases i <;> decide
  | succ t => rw [Function.iterate_succ_apply']; exact good_step _

private lemma word_len (t : ℕ) : t + 4 ≤ (step^[t+1] [0,0]).length := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Function.iterate_succ_apply' (n := t+1)]
    have h := len_step _ (word_good (t+1))
    omega

private lemma word_prefix {i j : ℕ} (h : i ≤ j) :
    step^[i] [0,0] <+: step^[j] [0,0] := by
  induction h with
  | refl => rfl
  | step h ih => exact ih.trans (iter_prefix_succ _)

theorem even_append (w : List ℕ) (a b : ℕ) (h : w.length % 2 = 0) :
    step (w ++ [a,b]) = step w ++ step [a,b] := by
  match w with
  | [] => simp [step]
  | [x] => simp at h
  | x::y::t =>
    simp only [List.cons_append]
    rw [step_cons x y (t ++ [a,b]), step_cons x y t, even_append t a b (by simp only [List.length_cons] at h; omega), List.append_assoc]

theorem enclosing_pair (f : ℕ → ℕ) (p : ℕ) (base : f 0 ≤ p)
    (hex : ∃ k, p < f k) : ∃ k, f k ≤ p ∧ p < f (k+1) := by
  have hgt := Nat.find_spec hex
  generalize he : Nat.find hex=j at hgt
  cases j with
  | zero => omega
  | succ k =>
    refine ⟨k,?_,hgt⟩
    by_contra h
    have := Nat.find_min' hex (show p < f k by omega)
    omega


open Finset

set_option maxHeartbeats 1400000 in
/-- Along a sequence of cuts with gaps between three and sixteen, the signed count
of ones is the sum of two alternating return-gap counts and an endpoint term.
Position indices and ranks of ones both start at zero. -/
theorem rank_certificate :
    let w := fun i : ℕ => A288991 (i+1)
    let p := Nat.nth (fun i => w i=1)
    let g := fun i => p (i+1)-p i
    let s := fun i : ℕ => if i%2=0 then (1:ℤ) else -1
    let D := fun n => ∑ i ∈ range n, s i * w i
    (∀ i, g i=3 ∨ g i=4 ∨ g i=7) ∧
    (∃ L : ℕ → ℕ, L 0=0 ∧ (∀ n, L n+3 ≤ L (n+1) ∧ L (n+1) ≤ L n+16) ∧
      ∀ n, D (L n) = (if n%2=0 then (0:ℤ) else 1) -
        2*(∑ i ∈ range n, if g i=7 then s i else 0) -
          (∑ i ∈ range n, if g i=4 ∧ p i%2=1 then s i else 0)) ∧
    (∀ m, D (2*m) = 2*(Nat.count (fun i => w (2*i)≠0) m : ℤ) -
      (Nat.count (fun i => w i≠0) (2*m) : ℤ)) := by
  classical
  let W (n : ℕ) := (List.range n).map fun i => A288991 (i+1)

  have W_succ (n : ℕ) : W (n+1) = W n ++ [A288991 (n+1)] := by
    simp [W, List.range_succ]

  have word_take (n j : ℕ) (hj : n+3 ≤ j) :
      W n = (step^[j] [0,0]).take n := by
    induction n with
    | zero => simp [W]
    | succ n ih =>
      have hs := word_len (n+2)
      rw [show n+2+1 = n+1+2 by omega] at hs
      have hpre := word_prefix (show n+1+2 ≤ j by omega)
      have hlen := hpre.length_le
      have hi : n < (step^[j] [0,0]).length := by omega
      have hv : A288991 (n+1) = (step^[j] [0,0])[n] := by
        unfold A288991
        simp only [Nat.add_sub_cancel]
        rw [← getD_of_prefix hpre (by omega : n < (step^[n+1+2] [0,0]).length)]
        simp [List.getD, hi]
      rw [W_succ, ih (by omega), ← List.take_concat_get' _ _ hi, hv]

  have fixed_prefix (n : ℕ) : W (step (W n)).length = step (W n) := by
    let j := n + (step (W n)).length + 4
    have hp : W n <+: step^[j] [0,0] := by
      rw [word_take n j (by dsimp [j]; omega)]
      exact List.take_prefix ..
    obtain ⟨suffix,hs⟩ := hp
    have hq : step (W n) <+: step^[j+1] [0,0] := by
      rw [Function.iterate_succ_apply', ← hs]
      exact step_prefix .. 
    rw [word_take _ (j+1) (by dsimp [j]; omega)]
    exact (List.prefix_iff_eq_take.mp hq).symm



  /- Zero-based letters of Kimberling's fixed word. -/
  let bit (i : ℕ) := A288991 (i+1)

  let image : Ordering → List ℕ := fun t =>
    match t with
    | .lt => [0,0,1,0]
    | .eq => [0,0,1]
    | .gt => [0,0,0]

  let tile (k : ℕ) : Ordering :=
    if bit (2*k) = 0 then
      if bit (2*k+1) = 0 then .lt else .eq
    else .gt

  have tile_spec (k : ℕ) :
      (tile k = .lt ∧ bit (2*k) = 0 ∧ bit (2*k+1) = 0) ∨
      (tile k = .eq ∧ bit (2*k) = 0 ∧ bit (2*k+1) = 1) ∨
      (tile k = .gt ∧ bit (2*k) = 1 ∧ bit (2*k+1) = 0) := by
    have hx : bit (2*k) ≤ 1 := A_le_one _
    have hy : bit (2*k+1) ≤ 1 := A_le_one _
    have hxy : bit (2*k) = 1 → bit (2*k+1) = 0 := no_two_ones (by omega)
    by_cases h : bit (2*k) = 0
    · by_cases h' : bit (2*k+1) = 0
      · exact Or.inl ⟨by simp [tile,h,h'],h,h'⟩
      · exact Or.inr (Or.inl ⟨by simp [tile,h,h'],h,by omega⟩)
    · exact Or.inr (Or.inr ⟨by simp [tile,h],by omega,hxy (by omega)⟩)

  let cut (k : ℕ) := (step (W (2*k))).length

  have extend (k : ℕ) :
      step (W (2*(k+1))) = step (W (2*k)) ++ (image (tile k)) := by
    rw [show 2*(k+1)=2*k+1+1 by omega, W_succ, W_succ, List.append_assoc]
    change step (W (2*k) ++ [bit (2*k),bit (2*k+1)]) = _
    rw [even_append _ _ _ (by simp [W])]
    rcases tile_spec k with ⟨t,x,y⟩ | ⟨t,x,y⟩ | ⟨t,x,y⟩ <;> simp [x,y,t,step,image]

  have cut_zero : cut 0 = 0 := rfl

  have cut_succ (k : ℕ) : cut (k+1) = cut k + (image (tile k)).length := by
    unfold cut
    rw [extend, List.length_append]

  have image_len (t : Ordering) : 3 ≤ (image t).length ∧ (image t).length ≤ 4 := by
    cases t <;> decide

  have cut_growth (k : ℕ) : 3*k ≤ cut k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [cut_succ]
      have h := (image_len (tile k)).1
      omega

  have at_image (k r : ℕ) (hr : r < (image (tile k)).length) :
      bit (cut k+r) = (image (tile k))[r] := by
    let n := cut (k+1)
    have hlen : cut k+r < n := by dsimp [n]; rw [cut_succ]; omega
    have hp : W n = step (W (2*k)) ++ (image (tile k)) := (fixed_prefix (2*(k+1))).trans (extend k)
    have hg := congrArg (fun l : List ℕ => l.getD (cut k+r) 0) hp
    have hf : (W n).getD (cut k+r) 0 = bit (cut k+r) := by
      simp [W, List.getD, hlen, bit]
    have hh : (step (W (2*k)) ++ (image (tile k))).getD (cut k+r) 0 = (image (tile k))[r] := by
      change List.getD (step (W (2*k)) ++ (image (tile k))) ((step (W (2*k))).length+r) 0 = _
      simp [List.getD, hr]
    exact hf.symm.trans (hg.trans hh)

  have lead_zero (k : ℕ) : bit (cut k) = 0 ∧ bit (cut k+1) = 0 := by
    have h0 := at_image k 0 (by have := (image_len (tile k)).1; omega)
    have h1 := at_image k 1 (by have := (image_len (tile k)).1; omega)
    cases e : tile k <;> simp [e,image] at h0 h1 <;> exact ⟨h0,h1⟩

  have center (k : ℕ) :
      bit (cut k+2) = if tile k = .gt then 0 else 1 := by
    have h := at_image k 2 (by have := (image_len (tile k)).1; omega)
    cases e : tile k <;> simpa [e,image] using h

  have locate (p : ℕ) : ∃ k, cut k ≤ p ∧ p < cut (k+1) := by
    have hex : ∃ k, p < cut k := ⟨p+1,by have := cut_growth (p+1); omega⟩
    let j := Nat.find hex
    have hj : p < cut j := Nat.find_spec hex
    obtain ⟨k,hk⟩ : ∃ k, j=k+1 := by
      cases e : j with
      | zero => simp [e,cut_zero] at hj
      | succ k => exact ⟨k,rfl⟩
    refine ⟨k,?_,by simpa [← hk] using hj⟩
    by_contra h
    have : Nat.find hex ≤ k := Nat.find_min' hex (by omega)
    change j ≤ k at this
    omega

  have center_unique (t : Ordering) (r : ℕ) (hr : r<(image t).length) (h : (image t)[r]=1) :
      r=2 ∧ t≠.gt := by
    clear * - t r hr h
    cases t <;> simp [image] at hr <;> interval_cases r <;> simp_all [image]

  have locate_one {p : ℕ} (hp : bit p = 1) :
      ∃ k, p = cut k+2 ∧ tile k ≠ .gt := by
    obtain ⟨k,hlo,hhi⟩ := locate p
    let r := p-cut k
    have eqn : p=cut k+r := by dsimp [r]; omega
    have hr : r < (image (tile k)).length := by rw [cut_succ] at hhi; omega
    have h := at_image k r hr
    rw [← eqn,hp] at h
    obtain ⟨h₂,ht⟩ := center_unique (tile k) r hr h.symm
    exact ⟨k,by omega,ht⟩

  have after_two {p : ℕ} (hp : bit p = 1) :
      bit (p+1)=0 ∧ bit (p+2)=0 := by
    obtain ⟨k,hk,ht⟩ := locate_one hp
    have hn := lead_zero (k+1)
    rw [cut_succ] at hn
    cases e : tile k with
    | lt =>
      have h3 := at_image k 3 (by simp [e,image])
      simp [e,image] at h3 hn
      rw [hk]
      exact ⟨h3,hn.1⟩
    | eq =>
      simp [e,image] at hn
      rw [hk]
      exact ⟨hn.1,hn.2⟩
    | gt => exact False.elim (ht e)



  have cut_mono : StrictMono cut := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [cut_succ]
    have := (image_len (tile k)).1
    omega

  have no_bc {k : ℕ} (hb : tile k = .eq) : tile (k+1) ≠ .gt := by
    intro hc
    have h := tile_spec k
    have h' := tile_spec (k+1)
    have hh : bit (2*k)=0 ∧ bit (2*k+1)=1 := by simpa [hb] using h
    have hx := hh.2
    have hy : bit (2*(k+1))=1 := by
      clear * - hc h'
      rcases h' with ⟨t,_,_⟩ | ⟨t,_,_⟩ | ⟨_,y,_⟩ <;> simp_all
    have hz := (after_two hx).1
    rw [show 2*k+1+1=2*(k+1) by omega,hy] at hz
    contradiction

  have no_cc {k : ℕ} (hc : tile k = .gt) : tile (k+1) ≠ .gt := by
    intro hc'
    have hfirst {j : ℕ} (h : tile j = .gt) : bit (2*j)=1 := by
      clear * - tile_spec j h
      rcases tile_spec j with ⟨t,_,_⟩ | ⟨t,_,_⟩ | ⟨_,y,_⟩ <;> simp_all
    have hz := (after_two (hfirst hc)).2
    rw [show 2*k+2=2*(k+1) by omega,hfirst hc'] at hz
    contradiction

  /- The next one after position p occurs at p+g. -/
  let IsGap (p g : ℕ) : Prop :=
    bit (p+g)=1 ∧ ∀ u, 0<u → u<g → bit (p+u)=0

  have consecutive_centers (a b : ℕ) (hb : tile b ≠ .gt) (hab : a < b)
      (empty : ∀ k, a<k → k<b → tile k=.gt) : IsGap (cut a+2) (cut b-cut a) := by
    have hle := (cut_mono hab).le
    constructor
    · rw [show cut a+2+(cut b-cut a)=cut b+2 by omega,center,if_neg hb]
    · intro u hu hlt
      by_contra h
      have hle1 : bit (cut a+2+u) ≤ 1 := A_le_one _
      obtain ⟨k,hk,ht⟩ := locate_one (show bit (cut a+2+u)=1 by omega)
      have ak : a<k := cut_mono.lt_iff_lt.mp (by omega)
      have kb : k<b := cut_mono.lt_iff_lt.mp (by omega)
      exact ht (empty k ak kb)

  have distances {p : ℕ} (hp : bit p=1) :
      IsGap p 3 ∨ IsGap p 4 ∨ IsGap p 7 := by
    obtain ⟨k,rfl,hself⟩ := locate_one hp
    by_cases hc : tile (k+1)=.gt
    · have ha : tile k=.lt := by
        cases ht : tile k with
        | lt => rfl
        | eq => exact False.elim (no_bc ht hc)
        | gt => exact False.elim (hself ht)
      have h := consecutive_centers k (k+1+1) (no_cc hc) (by omega) (by
        intro j hj hj'
        have eqj : j=k+1 := by omega
        exact eqj ▸ hc)
      rw [cut_succ (k+1),cut_succ k,ha,hc] at h
      exact Or.inr (Or.inr (by simpa [image,Nat.add_assoc] using h))
    · have h := consecutive_centers k (k+1) hc (by omega) (by omega)
      rw [cut_succ] at h
      cases ht : tile k with
      | lt => exact Or.inr (Or.inl (by simpa [ht,image] using h))
      | eq => exact Or.inl (by simpa [ht,image] using h)
      | gt => exact False.elim (hself ht)

  let gap (p : ℕ) := if bit (p+3)=1 then 3 else if bit (p+4)=1 then 4 else 7

  have gap_spec {p : ℕ} (hp : bit p=1) : IsGap p (gap p) := by
    rcases distances hp with h|h|h
    · simpa [gap,h.1] using h
    · simpa [gap,h.1,h.2 3 (by decide) (by decide)] using h
    · simpa [gap,h.2 3 (by decide) (by decide),h.2 4 (by decide) (by decide)] using h

  have gap_cases (p : ℕ) : gap p=3 ∨ gap p=4 ∨ gap p=7 := by
    by_cases h : bit (p+3)=1
    · simp [gap,h]
    · by_cases h' : bit (p+4)=1 <;> simp [gap,h,h']

  /- The increasing enumeration of the zero-based positions of ones. -/
  let pos : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (2 : ℕ) (fun _ p => p + gap p)

  have pos_succ (n : ℕ) : pos (n+1) = pos n+gap (pos n) := rfl

  have pos_one (n : ℕ) : bit (pos n)=1 := by
    induction n with
    | zero =>
      have h := lead_zero 0
      simp only [cut_zero] at h
      have ha : tile 0=.lt := by simp [tile,h.1,h.2]
      simpa [pos,ha,cut_zero] using center 0
    | succ n ih => exact (gap_spec ih).1

  have pos_growth (n : ℕ) : 2+3*n ≤ pos n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have g := gap_cases (pos n)
      rw [pos_succ]
      omega

  have covers {p : ℕ} (hp : bit p=1) : ∃ n, pos n=p := by
    have hmin : 2 ≤ p := by
      have ht := lead_zero 0
      simp only [cut_zero,Nat.zero_add] at ht
      by_contra hlt
      rcases (show p=0 ∨ p=1 by omega) with h|h
      · rw [h,ht.1] at hp; contradiction
      · rw [h,ht.2] at hp; contradiction
    obtain ⟨n,hle,hgt⟩ := enclosing_pair pos p (by change 2 ≤ p; exact hmin)
      ⟨p+1,by have := pos_growth (p+1); omega⟩
    refine ⟨n,?_⟩
    apply le_antisymm hle
    apply Nat.le_of_not_gt
    intro hlt
    have hn := gap_spec (pos_one n)
    have hd : 0<p-pos n ∧ p-pos n<gap (pos n) := by rw [pos_succ] at hgt; omega
    have hz := hn.2 (p-pos n) hd.1 hd.2
    rw [Nat.add_sub_of_le hle,hp] at hz
    contradiction

  let anchor (p : ℕ) := (p-1)/2

  let headPairs (p : ℕ) := if p%2=0 then 2 else 1

  /- The number of extra 00 pairs after the initial 01 or 00,10. -/
  let fillers (p : ℕ) := if gap p=7 then 2 else if gap p=4 ∧ p%2=1 then 1 else 0

  have anchor_next (p : ℕ) (hp : 2 ≤ p) :
      anchor (p+gap p) = anchor p + headPairs p + fillers p := by
    rcases gap_cases p with g|g|g <;> by_cases h : p%2=0 <;>
      simp [anchor,headPairs,fillers,g,h] <;> first | omega | split_ifs <;> omega

  have before_two {p : ℕ} (hp : bit p=1) (hmin : 2≤p) :
      bit (p-1)=0 ∧ bit (p-2)=0 := by
    have zero_of (i d : ℕ) (eqn : i+d=p) (hd : d=1 ∨ d=2) : bit i=0 := by
      by_contra hn
      have hle : bit i ≤ 1 := A_le_one _
      have ⟨h1,h2⟩ := after_two (show bit i=1 by omega)
      rcases hd with rfl|rfl
      · rw [eqn,hp] at h1; contradiction
      · rw [eqn,hp] at h2; contradiction
    exact ⟨zero_of _ 1 (by omega) (Or.inl rfl), zero_of _ 2 (by omega) (Or.inr rfl)⟩

  have tile_of_bits_a {k : ℕ} (x : bit (2*k)=0) (y : bit (2*k+1)=0) : tile k=.lt := by
    simp [tile,x,y]

  have even_header {p : ℕ} (hp : bit p=1) (hmin : 2≤p) (he : p%2=0) :
      tile (anchor p)=.lt ∧ tile (anchor p+1)=.gt := by
    obtain ⟨h1,h2⟩ := before_two hp hmin
    have x : 2*anchor p=p-2 := by unfold anchor; omega
    have y : 2*anchor p+1=p-1 := by omega
    have z : 2*(anchor p+1)=p := by omega
    exact ⟨tile_of_bits_a (by simpa [x] using h2) (by simpa [y] using h1),
      by simp [tile,z,hp]⟩

  have odd_header {p : ℕ} (hp : bit p=1) (hmin : 2≤p) (ho : p%2≠0) :
      tile (anchor p)=.eq := by
    have h1 := (before_two hp hmin).1
    have x : 2*anchor p=p-1 := by unfold anchor; omega
    have y : 2*anchor p+1=p := by omega
    have hzero : bit (2*anchor p)=0 := by rw [x,h1]
    dsimp only [tile]
    rw [if_pos hzero,y,hp,if_neg (by decide)]

  have filler_tiles {p j : ℕ} (hp : bit p=1) (hmin : 2≤p)
      (lo : anchor p + headPairs p ≤ j) (hi : j < anchor (p+gap p)) : tile j=.lt := by
    have after : p<2*j := by
      unfold anchor headPairs at lo
      split at lo <;> omega
    have before : 2*j+1<p+gap p := by unfold anchor at hi; omega
    have hz (i : ℕ) (h1 : p < i) (h2 : i < p+gap p) : bit i=0 := by
      have h := (gap_spec hp).2 (i-p) (by omega) (by omega)
      simpa [Nat.add_sub_of_le h1.le] using h
    exact tile_of_bits_a (hz _ after (by omega)) (hz _ (by omega) before)

  let sign (i : ℕ) : ℤ := if i%2=0 then 1 else -1

  have sign_zero : sign 0=1 := rfl

  have sign_add_one (i : ℕ) : sign (i+1) = -sign i := by
    unfold sign
    split_ifs <;> omega

  have sign_add_two (i : ℕ) : sign (i+2) = sign i := by
    simp [show i+2=i+1+1 by omega,sign_add_one]

  have sign_add_three (i : ℕ) : sign (i+3) = -sign i := by
    rw [show i+3=i+2+1 by omega,sign_add_one,sign_add_two]

  have sign_add_four (i : ℕ) : sign (i+4) = sign i := by
    rw [show i+4=i+2+2 by omega,sign_add_two,sign_add_two]

  /- The excess of ones on even zero-based positions in the prefix of length n. -/
  let discrepancy (n : ℕ) : ℤ := ∑ i ∈ range n, sign i*bit i

  have discrepancy_succ (n : ℕ) :
      discrepancy (n+1)=discrepancy n+sign n*bit n := by
    simp [discrepancy,sum_range_succ]

  have tile_effect_a {k : ℕ} (ht : tile k=.lt) :
      discrepancy (cut (k+1))=discrepancy (cut k)+sign (cut k) ∧
      sign (cut (k+1))=sign (cut k) := by
    have h0 := lead_zero k
    have h2 := center k
    have h3 := at_image k 3 (by simp [ht,image])
    have hc : cut (k+1)=cut k+4 := by simp [cut_succ,ht,image]
    simp [ht,image] at h2 h3
    rw [hc]
    refine ⟨?_,sign_add_four _⟩
    rw [discrepancy_succ (cut k+3),discrepancy_succ (cut k+2),
      discrepancy_succ (cut k+1),discrepancy_succ (cut k)]
    simp [h0.1,h0.2,h2,h3,sign_add_two]

  have tile_effect_short {k : ℕ} (ht : tile k≠.lt) :
      discrepancy (cut (k+1))=discrepancy (cut k)+(if tile k=.gt then 0 else sign (cut k)) ∧
      sign (cut (k+1))= -sign (cut k) := by
    have h0 := lead_zero k
    have h2 := center k
    have hc : cut (k+1)=cut k+3 := by
      rw [cut_succ]
      cases h : tile k with
      | lt => exact False.elim (ht h)
      | eq | gt => rfl
    rw [hc]
    refine ⟨?_,sign_add_three _⟩
    rw [discrepancy_succ (cut k+2),discrepancy_succ (cut k+1),discrepancy_succ (cut k)]
    by_cases h : tile k=.gt <;> simp [h0.1,h0.2,h2,h,sign_add_two]

  have header_effect {p : ℕ} (hp : bit p=1) (hmin : 2≤p) :
      discrepancy (cut (anchor p+headPairs p)) = discrepancy (cut (anchor p))+sign (cut (anchor p)) ∧
      sign (cut (anchor p+headPairs p)) = -sign (cut (anchor p)) := by
    by_cases he : p%2=0
    · obtain ⟨ha,hc⟩ := even_header hp hmin he
      have a := tile_effect_a ha
      have c := tile_effect_short (show tile (anchor p+1)≠.lt by simp [hc])
      simpa [headPairs,he,hc,a.1,a.2] using c
    · have hb := odd_header hp hmin he
      have b := tile_effect_short (show tile (anchor p)≠.lt by simp [hb])
      simpa [headPairs,he,hb] using b

  have run_a (k f : ℕ) (tiles : ∀ j < f, tile (k+j)=.lt) :
      discrepancy (cut (k+f))=discrepancy (cut k)+(f:ℤ)*sign (cut k) ∧
      sign (cut (k+f))=sign (cut k) := by
    induction f with
    | zero => simp
    | succ f ih =>
      have prev := ih (fun j hj => tiles j (by omega))
      have last := tile_effect_a (tiles f (by omega))
      rw [show k+(f+1)=k+f+1 by omega,last.1,last.2,prev.1,prev.2]
      constructor <;> push_cast <;> ring

  have return_effect {p : ℕ} (hp : bit p=1) (hmin : 2≤p) :
      discrepancy (cut (anchor (p+gap p))) =
        discrepancy (cut (anchor p))+sign (cut (anchor p))*(1-(fillers p:ℤ)) ∧
      sign (cut (anchor (p+gap p))) = -sign (cut (anchor p)) := by
    have head := header_effect hp hmin
    have tail := run_a (anchor p+headPairs p) (fillers p) (by
      intro j hj
      exact filler_tiles hp hmin (by omega) (by rw [anchor_next p hmin]; omega))
    rw [anchor_next p hmin,tail.1,tail.2,head.1,head.2]
    exact ⟨by ring,rfl⟩



  have enum_eq : pos = Nat.nth (fun i => bit i=1) := by
    have inc : StrictMono pos := strictMono_nat_of_lt_succ (fun n => by
      have := gap_cases (pos n); rw [pos_succ]; omega)
    have hrange : Set.range pos = Set.ofPred (fun i => bit i=1) := by
      ext p
      exact ⟨fun ⟨n,hn⟩ => hn ▸ pos_one n, fun h => covers h⟩
    have hinf : (Set.ofPred (fun i => bit i=1)).Infinite := hrange ▸ Set.infinite_range_of_injective inc.injective
    exact (inc.range_inj (Nat.nth_strictMono hinf)).mp (hrange.trans (Nat.range_nth_of_infinite hinf).symm)

  have cut_span (k f : ℕ) :
      cut k+3*f ≤ cut (k+f) ∧ cut (k+f) ≤ cut k+4*f := by
    induction f with
    | zero => simp
    | succ f ih =>
      rw [show k+(f+1)=k+f+1 by omega,cut_succ]
      have h := image_len (tile (k+f))
      omega

  let boundary (n : ℕ) := cut (anchor (pos n))

  have boundary_zero : boundary 0=0 := by
    simp [boundary,pos,anchor,cut_zero]

  have boundary_step (n : ℕ) :
      boundary n+3 ≤ boundary (n+1) ∧ boundary (n+1) ≤ boundary n+16 := by
    have hmin : 2 ≤ pos n := by have := pos_growth n; omega
    have hf : fillers (pos n) ≤ 2 := by unfold fillers; split_ifs <;> decide
    have hh : 1 ≤ headPairs (pos n) ∧ headPairs (pos n) ≤ 2 := by unfold headPairs; split <;> decide
    have hc := cut_span (anchor (pos n)) (headPairs (pos n)+fillers (pos n))
    unfold boundary
    rw [pos_succ,anchor_next _ hmin,Nat.add_assoc]
    omega

  have boundary_phase (n : ℕ) : sign (boundary n)=sign n := by
    induction n with
    | zero => rw [boundary_zero]
    | succ n ih =>
      have h := (return_effect (pos_one n) (by have := pos_growth n; omega)).2
      change sign (boundary (n+1))= -sign (boundary n) at h
      rw [h,ih,sign_add_one]

  have parity_sum_step (n : ℕ) :
      (if (n+1)%2=0 then (0:ℤ) else 1) = (if n%2=0 then 0 else 1)+sign n := by
    unfold sign
    split_ifs <;> omega

  have boundary_sum (n : ℕ) :
      discrepancy (boundary n) = (if n%2=0 then (0:ℤ) else 1) -
        2*(∑ i ∈ range n, if gap (pos i)=7 then sign i else 0) -
          (∑ i ∈ range n, if gap (pos i)=4 ∧ pos i%2=1 then sign i else 0) := by
    induction n with
    | zero => simp [discrepancy,boundary_zero]
    | succ n ih =>
      have h := (return_effect (pos_one n) (by have := pos_growth n; omega)).1
      change discrepancy (boundary (n+1))=discrepancy (boundary n)+sign (boundary n)*(1-(fillers (pos n):ℤ)) at h
      rw [h,boundary_phase,ih,parity_sum_step,sum_range_succ,sum_range_succ]
      have lin :
          sign n*(1-(fillers (pos n):ℤ)) = sign n -
            2*(if gap (pos n)=7 then sign n else 0) -
              (if gap (pos n)=4 ∧ pos n%2=1 then sign n else 0) := by
        rcases gap_cases (pos n) with g|g|g <;> by_cases ho : pos n%2=1 <;> simp [fillers,g,ho] <;> ring
      rw [lin]
      ring

  have discrepancy_even (m : ℕ) :
      discrepancy (2*m) = 2*(Nat.count (fun i => bit (2*i)≠0) m : ℤ) -
        (Nat.count (fun i => bit i≠0) (2*m) : ℤ) := by
    induction m with
    | zero => simp [discrepancy]
    | succ m ih =>
      have hx : bit (2*m)≤1 := A_le_one _
      have hy : bit (2*m+1)≤1 := A_le_one _
      have he := (show sign (2*m)=1 by simp [sign])
      have ho : sign (2*m+1)= -1 := by rw [sign_add_one,he]
      rw [show 2*(m+1)=2*m+1+1 by omega,discrepancy_succ,discrepancy_succ,ih,he,ho]
      rw [Nat.count_succ,Nat.count_succ,Nat.count_succ]
      rcases (show bit (2*m)=0 ∨ bit (2*m)=1 by omega) with x|x <;>
        rcases (show bit (2*m+1)=0 ∨ bit (2*m+1)=1 by omega) with y|y <;> simp [x,y] <;> ring
  change
    (∀ i : ℕ, _ ∨ _ ∨ _) ∧
    (∃ L : ℕ → ℕ, L 0=0 ∧ _ ∧ ∀ n, discrepancy (L n) =
      (if n%2=0 then (0:ℤ) else 1) -
      2*(∑ i ∈ range n, if Nat.nth (fun i => bit i=1) (i+1)-Nat.nth (fun i => bit i=1) i=7 then sign i else 0) -
        (∑ i ∈ range n, if Nat.nth (fun i => bit i=1) (i+1)-Nat.nth (fun i => bit i=1) i=4 ∧
          Nat.nth (fun i => bit i=1) i%2=1 then sign i else 0)) ∧ _
  have gaps_nth (i : ℕ) :
      Nat.nth (fun i => bit i=1) (i+1)-Nat.nth (fun i => bit i=1) i=gap (pos i) := by
    rw [← enum_eq,pos_succ,Nat.add_sub_cancel_left]
  refine ⟨?_,⟨boundary,boundary_zero,boundary_step,?_⟩,discrepancy_even⟩
  · intro i
    let d := Nat.nth (fun i => bit i=1) (i+1)-Nat.nth (fun i => bit i=1) i
    change d=3 ∨ d=4 ∨ d=7
    have hd : d=gap (pos i) := gaps_nth i
    rw [hd]
    exact gap_cases (pos i)
  · intro n
    simp only [← enum_eq,pos_succ,Nat.add_sub_cancel_left]
    exact boundary_sum n

end KimberlingDecode

namespace KimberlingDecode
open Finset Filter
open scoped Topology

/-- Absolute signed prefix counts of a binary word change by at most the length added. -/
theorem prefix_lipschitz (w : ℕ → ℕ) (hw : ∀ i, w i ≤ 1) (s : ℕ → ℤ)
    (hs : ∀ i, |(s i:ℝ)| = 1) (a n : ℕ) (ha : a ≤ n) :
    |((∑ i ∈ range n, s i*w i : ℤ):ℝ) -
      ((∑ i ∈ range a, s i*w i : ℤ):ℝ)| ≤ ((n-a:ℕ):ℝ) := by
  have extend (f : ℕ) :
      |((∑ i ∈ range (a+f), s i*w i : ℤ):ℝ) -
       ((∑ i ∈ range a, s i*w i : ℤ):ℝ)| ≤ (f:ℝ) := by
    induction f with
    | zero => simp
    | succ f ih =>
      rw [show a+(f+1)=a+f+1 by omega,sum_range_succ]
      rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_succ]
      let X : ℝ := ((∑ i ∈ range (a+f), s i*w i : ℤ):ℝ)
      let Y : ℝ := ((∑ i ∈ range a, s i*w i : ℤ):ℝ)
      let z : ℝ := (s (a+f):ℝ)*(w (a+f):ℝ)
      have h : |z| ≤ 1 := by
        dsimp [z]
        rw [abs_mul,hs,one_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hw _
      change |X+z-Y| ≤ (f:ℝ)+1
      calc
        |X+z-Y| = |(X-Y)+z| := by ring_nf
        _ ≤ |X-Y|+|z| := abs_add_le .. 
        _ ≤ f+1 := add_le_add ih h
  simpa only [Nat.add_sub_of_le ha] using extend (n-a)

/-- A signed discrepancy observed at cuts at most sixteen positions apart is
sublinear if its two alternating gap statistics are sublinear. -/
theorem transfer_rank_counts (D S T : ℕ → ℝ) (L : ℕ → ℕ) (zero : L 0=0)
    (steps : ∀ n, L n+3 ≤ L (n+1) ∧ L (n+1) ≤ L n+16)
    (lipschitz : ∀ a n, a ≤ n → |D n-D a| ≤ ((n-a:ℕ):ℝ))
    (identity : ∀ j, |D (L j)| ≤ 1+2*|S j|+|T j|)
    (hS : ∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0≤B ∧ ∀ j : ℕ, |S j| ≤ ε*j+B)
    (hT : ∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0≤B ∧ ∀ j : ℕ, |T j| ≤ ε*j+B) :
    Tendsto (fun m : ℕ => D (2*m)/2/m) atTop (𝓝 0) := by
  have grows (n : ℕ) : n ≤ L n := by
    induction n with
    | zero => omega
    | succ n ih => have := (steps n).1; omega
  have bracket (p : ℕ) : ∃ j, L j ≤ p ∧ p < L (j+1) := by
    have hex : ∃ k, p < L k := ⟨p+1,by have := grows (p+1); omega⟩
    have hgt := Nat.find_spec hex
    generalize he : Nat.find hex=k at hgt
    cases k with
    | zero => rw [zero] at hgt; omega
    | succ k =>
      refine ⟨k,?_,hgt⟩
      by_contra h
      have := Nat.find_min' hex (show p < L k by omega)
      omega
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨Bs,hBs,estS⟩ := hS (ε/6) (by positivity)
  obtain ⟨Bt,hBt,estT⟩ := hT (ε/6) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt ((17+2*Bs+Bt)/ε)
  refine ⟨N+1,fun m hm => ?_⟩
  have hpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨j,hlo,hhi⟩ := bracket (2*m)
  have hd := lipschitz _ _ hlo
  have height := (steps j).2
  have price : ((2*m-L j:ℕ):ℝ) ≤ 16 := by exact_mod_cast (show 2*m-L j ≤ 16 by omega)
  have index : (j:ℝ) ≤ 2*m := by exact_mod_cast ((grows j).trans hlo)
  have est := abs_add_le (D (2*m)-D (L j)) (D (L j))
  rw [sub_add_cancel] at est
  have upper : |D (2*m)| ≤ 17+2*Bs+Bt+ε*m := by
    nlinarith [identity j,estS j,estT j,mul_nonneg he.le (sub_nonneg.mpr index)]
  have hn : (N:ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
  have small := (div_lt_iff₀ he).mp hN
  rw [Real.dist_eq,sub_zero,abs_div,abs_div,abs_of_pos hpos,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (div_lt_iff₀ hpos).mpr
  nlinarith [mul_nonneg he.le (sub_nonneg.mpr hn)]

end KimberlingDecode

namespace OMA.R_oeis_a288992_R1_H2_R1_H2_R1
open Finset Filter OMA.S_oeis_a288992
open scoped Topology

/-- Seven-gaps have sublinear excess at even ranks among the successive ones. -/
def H1 : Prop :=
  let p := Nat.nth (fun i : ℕ => A288991 (i+1)=1)
  ∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0≤B ∧ ∀ n : ℕ,
    |((∑ i ∈ range n, if p (i+1)-p i=7 then
      (if i%2=0 then (1:ℤ) else -1) else 0 : ℤ):ℝ)| ≤ ε*n+B

/-- Four-gaps beginning at an odd zero-based position have sublinear rank bias. -/
def H2 : Prop :=
  let p := Nat.nth (fun i : ℕ => A288991 (i+1)=1)
  ∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0≤B ∧ ∀ n : ℕ,
    |((∑ i ∈ range n, if p (i+1)-p i=4 ∧ p i%2=1 then
      (if i%2=0 then (1:ℤ) else -1) else 0 : ℤ):ℝ)| ≤ ε*n+B

theorem main : H1 → H2 → OMA.R_oeis_a288992_R1_H2_R1.H2 := by
  classical
  intro seven four
  let w := fun i : ℕ => A288991 (i+1)
  let p := Nat.nth (fun i => w i=1)
  let g := fun i => p (i+1)-p i
  let s := fun i : ℕ => if i%2=0 then (1:ℤ) else -1
  let D := fun n => (∑ i ∈ range n, s i*w i : ℤ)
  let S := fun n => (∑ i ∈ range n, if g i=7 then s i else 0 : ℤ)
  let T := fun n => (∑ i ∈ range n, if g i=4 ∧ p i%2=1 then s i else 0 : ℤ)
  obtain ⟨_,⟨L,zero,steps,formula⟩,parity⟩ := KimberlingDecode.rank_certificate
  change ∀ n, D (L n)=(if n%2=0 then (0:ℤ) else 1)-2*S n-T n at formula
  change ∀ m, D (2*m)=2*(Nat.count (fun i => w (2*i)≠0) m : ℤ) -
    (Nat.count (fun i => w i≠0) (2*m) : ℤ) at parity
  have lipschitz (a n : ℕ) (hn : a≤n) :
      |(D n:ℝ)-(D a:ℝ)| ≤ ((n-a:ℕ):ℝ) :=
    KimberlingDecode.prefix_lipschitz w (fun i => KimberlingDecode.A_le_one _) s
      (fun i => by by_cases h : i%2=0 <;> simp [s,h]) _ _ hn
  have upper (n : ℕ) : |(D (L n):ℝ)| ≤ 1+2*|(S n:ℝ)|+|(T n:ℝ)| := by
    let x : ℝ := if n%2=0 then 0 else 1
    have hx : |x| ≤ 1 := by dsimp [x]; split <;> norm_num
    have h : (D (L n):ℝ) = x-2*(S n:ℝ)-(T n:ℝ) := by
      rw [formula]
      push_cast
      by_cases he : n%2=0 <;> simp [x,he]
    rw [h]
    calc
      |x-2*(S n:ℝ)-(T n:ℝ)| ≤ |x-2*(S n:ℝ)|+|(T n:ℝ)| := abs_sub .. 
      _ ≤ |x|+|2*(S n:ℝ)|+|(T n:ℝ)| := add_le_add (abs_sub ..) le_rfl
      _ ≤ _ := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have limit := KimberlingDecode.transfer_rank_counts (fun n => (D n:ℝ))
    (fun n => (S n:ℝ)) (fun n => (T n:ℝ)) L zero steps lipschitz upper seven four
  have term (m : ℕ) : (D (2*m):ℝ)/2/m =
      ((Nat.count (fun i => w (2*i)≠0) m : ℝ) -
       (Nat.count (fun i => w i≠0) (2*m) : ℝ)/2)/m := by
    rw [parity]
    push_cast
    ring
  simpa only [term,w,OMA.R_oeis_a288992_R1_H2_R1.H2] using limit

end OMA.R_oeis_a288992_R1_H2_R1_H2_R1
