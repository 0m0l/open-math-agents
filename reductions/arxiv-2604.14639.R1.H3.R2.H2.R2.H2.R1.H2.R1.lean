import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1

/-!
# arxiv-2604.14639.R1.H3.R2.H2.R2.H2.R1.H2.R1

Distinct maximum in the three-index Glasby–Paseman window.

At unit weight this removes every power at least six times the integer
window center floor((m+3)/3), uniformly for all target rows m ≥ 5.
The proof bounds the powered binomial tails geometrically, compares the
three window neighbors according to parity, and exhibits the unique
winner within that window. It does not claim global unimodality.
The language of peak location and earlier explicit powers follows Byun–Poznanović
(arXiv:2604.14639) and Schubr, *Location and uniqueness of the maximum in
generalized Glasby–Paseman sequences*, edition 6 (December 2026).
-/
-- Credit: @damred
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1
open Finset OMA.S_arxiv_2604_14639

set_option maxHeartbeats 3500000 in
private theorem gpWindowSelect (m p : ℕ) (hm : 2 ≤ m) (hp : 0 < p)
    (choice : ∀ r : ℕ, 0 < r → r < m → m ≤ 3*r+1 → r ≤ (m+3)/3 → (((2 ≤ r ∧ r%2=0 ∧ r+4 ≤ p) → OMA.S_arxiv_2604_14639.x (3*r+1) p 1 r < OMA.S_arxiv_2604_14639.x (3*r+1) p 1 (r+1) ∧ OMA.S_arxiv_2604_14639.x (3*r) p 1 (r+1) < OMA.S_arxiv_2604_14639.x (3*r) p 1 r) ∧
          (¬(2 ≤ r ∧ r%2=0 ∧ r+4 ≤ p) → OMA.S_arxiv_2604_14639.x (3*r+1) p 1 (r+1) < OMA.S_arxiv_2604_14639.x (3*r+1) p 1 r))) :
    ∃ t : ℕ, (m+3)/3 ≤ t+1 ∧ t ≤ (m+3)/3+1 ∧
      ∀ j ≤ m, j ≤ (m+3)/3+1 → j ≠ t → OMA.S_arxiv_2604_14639.x m p 1 j < OMA.S_arxiv_2604_14639.x m p 1 t := by
  classical
  have midpointPowers (a b c : ℝ) (p : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (h : 2*b ≤ a+c) : 2*b^p ≤ a^p+c^p := by
    have H := (convexOn_pow (𝕜:=ℝ) p).2 ha hc (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at H
    have hB := pow_le_pow_left₀ hb (show b ≤ 1/2*a+1/2*c by linarith) p
    linarith
  let wt (m p i : ℕ) : ℝ := (m.choose i:ℝ)^p
  let ps (m p r : ℕ) : ℝ := ∑ i ∈ range (r+1), wt m p i
  have wt_nonneg (m p i : ℕ) : 0  ≤  wt m p i := by unfold wt; positivity
  have ps_pos (m p r : ℕ) : 0 < ps m p r := by
    have h : wt m p 0  ≤  ps m p r := Finset.single_le_sum (f:=wt m p) (fun i _ => wt_nonneg ..) (by simp)
    have he : wt m p 0 = 1 := by simp [wt]
    linarith
  have rowMono (m M p r : ℕ) (hm : m ≤ M) :
      wt m p (r+1)*ps M p r  ≤  wt M p (r+1)*ps m p r := by
    unfold ps; rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hir : i ≤ r+1 := by have := Finset.mem_range.mp hi; omega
    have z : 0 < (r+1).choose i := Nat.choose_pos hir
    have ch : (m-i).choose (r+1-i)  ≤  (M-i).choose (r+1-i) :=
        Nat.choose_le_choose _ (by omega)
    have hn : m.choose (r+1)*M.choose i  ≤  M.choose (r+1)*m.choose i := by
      apply (Nat.le_of_mul_le_mul_right _ z)
      calc m.choose (r+1)*M.choose i*(r+1).choose i =
            (m.choose (r+1)*(r+1).choose i)*M.choose i := by ring
           _ = (m.choose i*(m-i).choose (r+1-i))*M.choose i := by rw [Nat.choose_mul hir]
           _  ≤  (m.choose i*(M-i).choose (r+1-i))*M.choose i := by gcongr
           _ = (M.choose (r+1)*(r+1).choose i)*m.choose i := by rw [Nat.choose_mul hir];ring
           _ = _ := by ring
    unfold wt; rw [←mul_pow,←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast hn
  have backwardUpper (M m p r : ℕ) (hm : m ≤ M) (K : ℝ)
      (h : ps M p (r+1)< K*ps M p r) : ps m p (r+1)< K*ps m p r := by
    have eM : ps M p (r+1) = ps M p r + wt M p (r+1) := Finset.sum_range_succ _ _
    have em : ps m p (r+1) = ps m p r + wt m p (r+1) := Finset.sum_range_succ _ _
    have a := rowMono m M p r hm
    have b := mul_lt_mul_of_pos_right h (ps_pos m p r)
    apply (lt_of_mul_lt_mul_right _ (ps_pos M p r).le)
    rw [eM] at b; rw [em]
    nlinarith
  have grow (m p i : ℕ) (hm : 3*i+2 ≤ m) : (2:ℝ)^p*wt m p i  ≤  wt m p (i+1) := by
    have H := Nat.choose_succ_right_eq m i
    have H2 : 2*m.choose i  ≤  m.choose (i+1) := by
      apply (Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i))
      rw [H]
      calc 2*m.choose i*(i+1) = m.choose i*(2*(i+1)) := by ring
           _  ≤  m.choose i*(m-i) := by gcongr;omega
    unfold wt; rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast H2
  have geometricStrict (m p i : ℕ) (hm : 3*i ≤ m) :
      ((2:ℝ)^p-1)*ps m p i < (2:ℝ)^p*wt m p i := by
    induction i with
    | zero => simp [wt,ps]
    | succ i ih =>
      have h := ih (by omega)
      have g := grow m p i (by omega)
      have e : ps m p (i+1) = ps m p i + wt m p (i+1) := Finset.sum_range_succ _ _
      rw [e]; nlinarith
  have prefixAscent (m p i : ℕ) (hm : 3*i+2 ≤ m) :
      (2:ℝ)^p*ps m p i < ps m p (i+1) := by
    have h := geometricStrict m p i (by omega)
    have g := grow m p i hm
    have e : ps m p (i+1) = ps m p i + wt m p (i+1) := Finset.sum_range_succ _ _
    rw [e]; nlinarith
  have pascalDoubling (n p : ℕ) (hp : 0 < p) : ps (n+1) p (n+1)  ≤  (2:ℝ)^p*ps n p n := by
    have sum2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 2*(a+b)^p  ≤  (2:ℝ)^p*(a^p+b^p) := by
      have H := midpointPowers a ((a+b)/2) b p ha (by positivity) hb (by linarith)
      rw [div_pow] at H
      have hpos : (0:ℝ) < 2^p := by positivity
      have H2 := mul_le_mul_of_nonneg_right H hpos.le
      field_simp [hpos.ne'] at H2
      nlinarith
    have step (i : ℕ) : 2*wt (n+1) p (i+1)  ≤  (2:ℝ)^p*(wt n p i+wt n p (i+1)) := by
      unfold wt; rw [Nat.choose_succ_succ']; push_cast
      exact sum2 _ _ (by positivity) (by positivity)
    have H := Finset.sum_le_sum (s:=range (n+1)) (fun i _ => step i)
    rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib] at H
    have full : ps (n+1) p (n+1) = ∑ i ∈ range (n+1), wt (n+1) p (i+1) + 1 := by
      dsimp only [ps]; rw [Finset.sum_range_succ']; simp [wt]
    have flank : (∑ i ∈ range (n+1), wt n p (i+1)) + 1 = ps n p n := by
      have e := Finset.sum_range_succ' (wt n p) (n+1)
      rw [Finset.sum_range_succ] at e
      simpa [wt,ps,zero_pow hp.ne'] using e.symm
    have K : (2:ℝ)  ≤  2^p := by
      have h := pow_le_pow_right₀ (show (1:ℝ)  ≤  2 by norm_num) (show 1 ≤ p by omega)
      simpa using h
    change (2:ℝ)*_  ≤  2^p*(ps n p n + _) at H
    rw [full]; nlinarith [congrArg (fun z : ℝ => (2:ℝ)^p*z) flank]
  let f (m p r : ℕ) : ℝ := OMA.S_arxiv_2604_14639.x m p 1 r
  have f_eq (m p r : ℕ) : f m p r = ps m p r / ps r p r := by
    simp [f,OMA.S_arxiv_2604_14639.x,ps,wt]
  have ascentX (m p r : ℕ) (hm : 3*r+2 ≤ m) (hp : 0 < p) : f m p r < f m p (r+1) := by
    rw [f_eq,f_eq,div_lt_div_iff₀ (ps_pos ..) (ps_pos ..)]
    have a := prefixAscent m p r hm
    have b := pascalDoubling r p hp
    calc ps m p r * ps (r+1) p (r+1)  ≤  ps m p r * ((2:ℝ)^p*ps r p r) :=
              mul_le_mul_of_nonneg_left b (ps_pos ..).le
         _ = ((2:ℝ)^p*ps m p r) * ps r p r := by ring
         _ < ps m p (r+1) * ps r p r := mul_lt_mul_of_pos_right a (ps_pos ..)
  let extra (p r : ℕ) : Prop := 2 ≤ r ∧ r%2 = 0 ∧ r+4 ≤ p
  let peak (m p : ℕ) : ℕ := if m = 3*((m+1)/3)+1 ∧ extra p ((m+1)/3) then (m+1)/3+1 else (m+1)/3
  let shape (p r : ℕ) : Prop :=
    (extra p r → f (3*r+1) p r < f (3*r+1) p (r+1) ∧ f (3*r) p (r+1) < f (3*r) p r) ∧
    (¬extra p r → f (3*r+1) p (r+1) < f (3*r+1) p r)
  have fBackward (m M p r : ℕ) (hm : m ≤ M) (H : f M p (r+1) < f M p r) :
      f m p (r+1) < f m p r := by
    let K := ps (r+1) p (r+1)/ps r p r
    have Kpos := ps_pos r p r
    have e : K*ps r p r = ps (r+1) p (r+1) := by dsimp [K]; field_simp
    rw [f_eq,f_eq,div_lt_div_iff₀ (ps_pos ..) (ps_pos ..)] at H ⊢
    have hM : ps M p (r+1) < K*ps M p r := by
      apply (lt_of_mul_lt_mul_right _ Kpos.le); rw [←e] at H; nlinarith
    have ha := mul_lt_mul_of_pos_right (backwardUpper M m p r hm K hM) Kpos
    rw [←e]; nlinarith
  have localAll (m p r : ℕ) (hm : 2 ≤ m) (hp : 0 < p) (hr : r < m) (hw : r ≤ (m+3)/3)
      (parent : ∀ j, 0 < j → j < m → m ≤ 3*j+1 → j ≤ (m+3)/3 → shape p j) :
      (r < peak m p → f m p r < f m p (r+1)) ∧ (peak m p ≤ r → f m p (r+1) < f m p r) := by
    by_cases left : 3*r+2 ≤ m
    · have hh : r < peak m p := by unfold peak; split <;> omega
      exact ⟨fun _ => ascentX m p r left hp, fun h => (by omega : False).elim⟩
    have rpos : 0 < r := by omega
    have H := parent r rpos hr (by omega) hw
    by_cases e : extra p r
    · by_cases eq : m = 3*r+1
      · have hq : (m+1)/3 = r := by omega
        have hh : peak m p = r+1 := by simp [peak,hq,eq,e,show (3*r+1+1)/3 = r by omega]
        exact ⟨fun _ => by simpa [eq] using (H.1 e).1,fun hs => (by omega : False).elim⟩
      · have hq : peak m p ≤ r := by unfold peak; split <;> omega
        exact ⟨fun h => (by omega : False).elim,fun _ => fBackward _ _ _ _ (by omega) (H.1 e).2⟩
    · have hq : peak m p ≤ r := by
        unfold peak
        split
        · rename_i h; obtain ⟨h1,h2⟩:=h; by_contra! hbad
          have eq : (m+1)/3 = r := by omega
          exact e (eq ▸ h2)
        · omega
      exact ⟨fun h => (by omega : False).elim,fun _ => fBackward _ _ _ _ (by omega) (H.2 e)⟩
  have peak_le (m p : ℕ) (hm : 2 ≤ m) : peak m p  ≤  m := by unfold peak; split <;> omega
  have allModes (m p j : ℕ) (hm : 2 ≤ m) (hp : 0 < p) (hj : j ≤ m) (wj : j ≤ (m+3)/3+1) (hn : j ≠ peak m p)
      (parent : ∀ r, 0 < r → r < m → m ≤ 3*r+1 → r ≤ (m+3)/3 → shape p r) :
      OMA.S_arxiv_2604_14639.x m p 1 j < OMA.S_arxiv_2604_14639.x m p 1 (peak m p) := by
    have hM := peak_le m p hm
    have wM : peak m p ≤ (m+3)/3+1 := by unfold peak; split <;> omega
    change f m p j < f m p (peak m p)
    rcases lt_or_gt_of_ne hn with h | h
    · have rise : ∀ k, j < k → k ≤ peak m p → f m p j < f m p k := by
        intro k; induction k with
        | zero => omega
        | succ k ih =>
          intro h1 h2
          have hs := (localAll m p k hm hp (by omega) (by omega) parent).1 (by omega)
          by_cases eq : j = k
          · simpa [eq] using hs
          · exact (ih (by omega) (by omega)).trans hs
      exact rise _ h (le_refl _)
    · have fall : ∀ k, peak m p < k → k ≤ m → k ≤ (m+3)/3+1 → f m p k < f m p (peak m p) := by
        intro k; induction k with
        | zero => omega
        | succ k ih =>
          intro h1 h2 hk
          have hs := (localAll m p k hm hp (by omega) (by omega) parent).2 (by omega)
          by_cases eq : peak m p = k
          · simpa [eq] using hs
          · exact hs.trans (ih (by omega) (by omega) (by omega))
      exact fall _ h hj wj
  have HH : ∀ r, 0 < r → r < m → m ≤ 3*r+1 → r ≤ (m+3)/3 → shape p r := choice
  refine ⟨peak m p, ?_, ?_, fun j hj wj hn => allModes m p j hm hp hj wj hn HH⟩
  · unfold peak; split <;> omega
  · unfold peak; split <;> omega

set_option maxHeartbeats 3000000 in
private theorem centralTailLocal (row power : ℕ) (hR : 2 ≤ row) (hL : 6*row ≤ power) :
    ((row%2=0 → OMA.S_arxiv_2604_14639.x (3*row+1) power 1 row < OMA.S_arxiv_2604_14639.x (3*row+1) power 1 (row+1)) ∧
    (row%2=1 → OMA.S_arxiv_2604_14639.x (3*row+1) power 1 (row+1) < OMA.S_arxiv_2604_14639.x (3*row+1) power 1 row)) ∧
    (row%2=0 → OMA.S_arxiv_2604_14639.x (3*row) power 1 (row+1) < OMA.S_arxiv_2604_14639.x (3*row) power 1 row) := by
  classical
  let W (n l i : ℕ) : ℝ := (n.choose i : ℝ)^l
  let S (n l j : ℕ) : ℝ := ∑ i ∈ range (j+1), W n l i
  have Wnonneg (n l i : ℕ) : 0 ≤ W n l i := by unfold W; positivity
  have step (n l i : ℕ) (hi : i < n/2) (hl : 3*(i+1) ≤ l) :
      8 * W n l i ≤ W n l (i+1) := by
    have hn : i ≤ n := by omega
    have hc : (0:ℝ) < i+1 := by positivity
    have hh : (i+1 : ℝ) ≤ l := by exact_mod_cast (show i+1 ≤ l by omega)
    have hnr : i+2 ≤ n-i := by omega
    have hv : (i+2 : ℝ) ≤ ((n-i : ℕ) : ℝ) := by exact_mod_cast hnr
    have hr : (n.choose (i+1) : ℝ) * (i+1) = n.choose i * ((n-i : ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n i
    have hmult : (1+(1:ℝ)/(i+1))*(n.choose i : ℝ) ≤ n.choose (i+1) := by
      apply (le_of_mul_le_mul_right _ hc)
      field_simp [hc.ne']; nlinarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) (n.choose i))]
    have hpos : (0:ℝ) ≤ 1/(i+1) := by positivity
    have hone : (1:ℝ) ≤ 1+1/(i+1) := by linarith
    have hbern := one_add_mul_le_pow (a:=(1:ℝ)/(i+1))
      (by linarith) (i+1)
    have he : 2 ≤ (1+(1:ℝ)/(i+1))^(i+1) := by
      push_cast at hbern
      field_simp [hc.ne'] at hbern ⊢
      linarith
    have he2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) he 3
    have hep : 8 ≤ (1+(1:ℝ)/(i+1))^l := by
      rw [←pow_mul] at he2
      have he3 : (8:ℝ) ≤ (1+1/(i+1 : ℝ))^((i+1)*3) := by simpa only [show (2:ℝ)^3=8 by norm_num] using he2
      exact he3.trans (pow_le_pow_right₀ hone (by omega))
    calc 8 * W n l i ≤ (1+(1:ℝ)/(i+1))^l * W n l i :=
            mul_le_mul_of_nonneg_right hep (Wnonneg ..)
         _ = ((1+(1:ℝ)/(i+1)) * (n.choose i:ℝ))^l := by rw [mul_pow]
         _ ≤ W n l (i+1) := pow_le_pow_left₀ (by positivity) hmult _
  have leftSum (n l j : ℕ) (hj : j ≤ n/2) (hl : 3*j ≤ l) : 7*S n l j ≤ 8*W n l j := by
    induction j with
    | zero => norm_num [S,W]
    | succ j ih =>
      have a := ih (by omega) (by omega)
      have b := step n l j (by omega) hl
      have h : S n l (j+1) = S n l j + W n l (j+1) := Finset.sum_range_succ _ _
      rw [h]; linarith
  have lower (n l j : ℕ) : W n l j ≤ S n l j := by
    exact Finset.single_le_sum (f:=W n l) (fun i _ => Wnonneg ..) (by simp)
  have full (n l : ℕ) (hl : 3*(n/2) ≤ l) : 7*S n l n ≤ 16 * W n l (n/2) := by
    let k := n/2
    let d := n-k
    have hsplit : k+1+d=n+1 := by dsimp [k,d]; omega
    have hsum : S n l n = S n l k + ∑ j ∈ range d, W n l (k+1+j) := by
      unfold S; rw [← hsplit]; exact Finset.sum_range_add (W n l) (k+1) d
    have href : (∑ j ∈ range d, W n l (k+1+j)) = ∑ j ∈ range d, W n l j := by
      rw [← Finset.sum_range_reflect (W n l) d]
      apply Finset.sum_congr rfl
      intro j hj
      have hj2 := Finset.mem_range.mp hj
      have hb : k+1+j ≤ n := by dsimp [d,k] at *; omega
      have he : d-1-j = n-(k+1+j) := by dsimp [d,k] at *; omega
      rw [he]; unfold W; rw [Nat.choose_symm hb]
    have hle : (∑ j ∈ range d, W n l j) ≤ S n l k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by dsimp [d,k]; omega))
      intro i _ _; exact Wnonneg .. 
    have hp := leftSum n l k (le_refl _) hl
    rw [hsum,href]; linarith
  have amplify (z : ℝ) (r l : ℕ) (hr : 0 < r) (hl : 6*r ≤ l)
      (hz : 1 + 2/(9*(r:ℝ)) ≤ z) : 128/49 < z^l := by
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    let u := 2/(9*(r:ℝ))
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have h := one_add_mul_le_pow (a:=u) (by linarith) (3*r)
    have he : (5:ℝ)/3 ≤ (1+u)^(3*r) := by
      have H : 1+((3*r:ℕ):ℝ)*u=5/3 := by push_cast; dsimp [u]; field_simp; ring
      linarith
    have hz1 : 1 ≤ z := by change 1+u ≤ z at hz; linarith
    have ha := he.trans (pow_le_pow_left₀ (by linarith : 0 ≤ 1+u) hz (3*r))
    have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5/3) ha 2
    rw [←pow_mul] at hb
    have hh : z^((3*r)*2) ≤ z^l := pow_le_pow_right₀ hz1 (by omega)
    nlinarith
  have highEven (r : ℝ) (hr : 2 ≤ r) :
    1+2/(9*r) ≤ ((2*r+1)/(r+1))/(2*(r+1)/(r+2)) := by
    have p : 0<r := by linarith
    field_simp; nlinarith [sq_nonneg (r-2)]
  have highOdd (r : ℝ) (hr : 1 ≤ r) :
    1+2/(9*r) ≤ 2/((2*r+1)/(r+1)) := by
    have p : 0<r := by linarith
    field_simp; nlinarith
  let B (n i : ℕ) : ℝ := n.choose i
  let M (j : ℕ) : ℝ := B j (j/2)
  let R (n j : ℕ) : ℝ := B n j / M j
  have bpos (n j : ℕ) (h : j ≤ n) : 0 < B n j := by
    unfold B; exact_mod_cast Nat.choose_pos h
  have mpos (j : ℕ) : 0 < M j := bpos _ _ (by omega)
  have denLower (l j : ℕ) : (M j)^l ≤ S j l j := by
    change W j l (j/2) ≤ ∑ i ∈ range (j+1), W j l i
    exact Finset.single_le_sum (f:=W j l) (fun i _ => Wnonneg ..) (Finset.mem_range.mpr (by omega))
  have xBounds (n l j : ℕ) (hj : j ≤ n/2) (hl : 3*j ≤ l) :
      7/16*(R n j)^l ≤ OMA.S_arxiv_2604_14639.x n l 1 j ∧
      OMA.S_arxiv_2604_14639.x n l 1 j ≤ 8/7*(R n j)^l := by
    have hD := denLower l j
    have hM : 0<(M j)^l := pow_pos (mpos _) _
    have hden := hM.trans_le hD
    have hfull := full j l (by omega)
    change 7*S j l j ≤ 16*(M j)^l at hfull
    have hlo := lower n l j
    have hhi := leftSum n l j hj hl
    change (B n j)^l ≤ S n l j at hlo
    change 7*S n l j ≤ 8*(B n j)^l at hhi
    have hB := pow_nonneg (bpos n j (by omega)).le l
    have hx : OMA.S_arxiv_2604_14639.x n l 1 j = S n l j/S j l j := by
      simp [OMA.S_arxiv_2604_14639.x,S,W]
    rw [hx]; dsimp only [R]; rw [div_pow]; constructor
    · apply (le_div_iff₀ hden).mpr
      apply (le_of_mul_le_mul_right _ hM)
      calc 7 / 16 * (B n j ^ l / M j ^ l) * S j l j * M j ^ l =
            7/16*(B n j)^l*S j l j := by field_simp
           _ ≤ (B n j)^l*(M j)^l := by nlinarith [mul_le_mul_of_nonneg_left hfull hB]
           _ ≤ _ := mul_le_mul_of_nonneg_right hlo hM.le
    · apply (div_le_iff₀ hden).mpr
      apply (le_of_mul_le_mul_right _ hM)
      calc S n l j * M j ^ l ≤ 8/7*(B n j)^l* M j ^ l := by
              nlinarith [mul_le_mul_of_nonneg_right hhi hM.le]
           _ ≤ 8/7*(B n j)^l * S j l j := mul_le_mul_of_nonneg_left hD (by positivity)
           _ = _ := by field_simp
  have strictMove (n l i j : ℕ) (hi : i ≤ n/2) (hj : j ≤ n/2)
      (hli : 3*i ≤ l) (hlj : 3*j ≤ l) (h : 128/49 < (R n j / R n i)^l) :
      OMA.S_arxiv_2604_14639.x n l 1 i < OMA.S_arxiv_2604_14639.x n l 1 j := by
    have hp : 0 < (R n i)^l := pow_pos (div_pos (bpos _ _ (by omega)) (mpos _)) _
    rw [div_pow] at h
    have hh := (lt_div_iff₀ hp).mp h
    have a := (xBounds n l i hi hli).2
    have b := (xBounds n l j hj hlj).1
    linarith
  have bRatio (r : ℕ) :
      B (3*r+1) (r+1) / B (3*r+1) r = (2*(r:ℝ)+1)/(r+1) := by
    have H := Nat.choose_succ_right_eq (3*r+1) r
    have hn : 3*r+1-r=2*r+1 := by omega
    rw [hn] at H
    have E : B (3*r+1) (r+1)*((r:ℝ)+1)=B (3*r+1) r*(2*(r:ℝ)+1) := by unfold B; exact_mod_cast H
    have ha := bpos (3*r+1) r (by omega)
    field_simp; linarith
  have mEven (r : ℕ) (h : r%2=0) :
      M (r+1)/M r = 2*((r:ℝ)+1)/(r+2) := by
    have he : (r+1)/2=r/2 := by omega
    have hn : 2*(r+1-r/2)=r+2 := by omega
    have H := Nat.choose_mul_succ_eq r (r/2)
    have E : (r.choose (r/2):ℝ)*((r:ℝ)+1)=((r+1).choose (r/2):ℝ)*((r+1-r/2:ℕ):ℝ) := by exact_mod_cast H
    have V : (2:ℝ)*((r+1-r/2:ℕ):ℝ)=r+2 := by exact_mod_cast hn
    have ha := bpos r (r/2) (by omega)
    unfold M B at *; rw [he]; field_simp; nlinarith
  have mOdd (r : ℕ) (h : r%2=1) :
      M (r+1)/M r = 2 := by
    have he : (r+1)/2=r/2+1 := by omega
    have hn : 2*(r/2+1)=r+1 := by omega
    have H := Nat.add_one_mul_choose_eq r (r/2)
    have E : ((r:ℝ)+1)*(r.choose (r/2):ℝ)=((r+1).choose (r/2+1):ℝ)*((r/2+1:ℕ):ℝ) := by exact_mod_cast H
    have V : (2:ℝ)*((r/2+1:ℕ):ℝ)=r+1 := by exact_mod_cast hn
    have hp : (0:ℝ)<((r/2+1:ℕ):ℝ) := by positivity
    have ha := bpos r (r/2) (by omega)
    unfold M B at *; rw [he]; apply (div_eq_iff ha.ne').mpr
    apply (mul_right_cancel₀ hp.ne')
    nlinarith
  have highTail (r l : ℕ) (hr : 2≤r) (hl : 6*r≤l) :
      (r%2=0 → OMA.S_arxiv_2604_14639.x (3*r+1) l 1 r < OMA.S_arxiv_2604_14639.x (3*r+1) l 1 (r+1)) ∧
      (r%2=1 → OMA.S_arxiv_2604_14639.x (3*r+1) l 1 (r+1) < OMA.S_arxiv_2604_14639.x (3*r+1) l 1 r) := by
    let m:=3*r+1
    have hB := bpos m r (by dsimp [m];omega)
    have hC := bpos m (r+1) (by dsimp [m];omega)
    have hM := mpos r
    have hN := mpos (r+1)
    have E : R m (r+1)/R m r = (B m (r+1)/B m r)/(M (r+1)/M r) := by unfold R; field_simp
    have O : R m r/R m (r+1) = (M (r+1)/M r)/(B m (r+1)/B m r) := by unfold R; field_simp
    constructor
    · intro h
      apply strictMove _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      apply amplify _ r l (by omega) hl
      change 1+2/(9*(r:ℝ)) ≤ R m (r+1)/R m r
      rw [E,mEven r h]; dsimp [m]; rw [bRatio]
      exact highEven _ (by exact_mod_cast hr)
    · intro h
      apply strictMove _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      apply amplify _ r l (by omega) hl
      change 1+2/(9*(r:ℝ)) ≤ R m r/R m (r+1)
      rw [O,mOdd r h]; dsimp [m]; rw [bRatio]
      exact highOdd _ (by exact_mod_cast (show 1≤r by omega))
  have splitRow (n l : ℕ) :
      S n l n = S n l (n/2) + ∑ j ∈ range (n-n/2),W n l j := by
     let k := n/2
     let d := n-k
     have hsplit : k+1+d = n+1 := by dsimp [k,d]; omega
     have ee : S n l n = S n l k + ∑ j ∈ range d, W n l (k+1+j) := by
       unfold S; rw [← hsplit]; exact Finset.sum_range_add (W n l) (k+1) d
     have rr : (∑ j ∈ range d, W n l (k+1+j)) = ∑ j ∈ range d, W n l j := by
       rw [← Finset.sum_range_reflect (W n l) d]
       apply Finset.sum_congr rfl
       intro j hj
       have hj2 := Finset.mem_range.mp hj
       have hb : k+1+j ≤ n := by dsimp [d,k] at *; omega
       have he : d-1-j = n-(k+1+j) := by dsimp [d,k] at *; omega
       rw [he]; unfold W; rw [Nat.choose_symm hb]
     rw [ee,rr]
  have centerEvenDown (r l : ℕ) (hr : 2 ≤ r) (hl : 6*r ≤ l) (even : r%2 = 0) :
      OMA.S_arxiv_2604_14639.x (3*r) l 1 (r+1) < OMA.S_arxiv_2604_14639.x (3*r) l 1 r := by
    let m:=3*r
    let t:=2*(r:ℝ)/(r+1)
    let g:=2*((r:ℝ)+1)/(r+2)
    have pd : 0 < (r:ℝ)+1 := by positivity
    have pe : 0 < (r:ℝ)+2 := by positivity
    have hrR : (2:ℝ) ≤ r := by exact_mod_cast hr
    have tg : t ≤ g := by dsimp [t,g]; apply (div_le_div_iff₀ pd pe).mpr; nlinarith
    have gl : (3:ℝ)/2  ≤  g := by dsimp [g]; apply (le_div_iff₀ pe).mpr; linarith
    have gep : (9:ℝ)/4  ≤  g^l := by
      have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)  ≤  3/2) gl 2
      have P := pow_le_pow_right₀ (show 1 ≤ g by linarith) (show 2 ≤ l by omega)
      norm_num at H; linarith
    have tneg : 0 ≤ t := by dsimp [t]; positivity
    have gap : 9*(1+t^l) < 14*g^l := by linarith [pow_le_pow_left₀ tneg tg l]
    have Mr := pow_pos (mpos r) l
    have Mn := pow_pos (mpos (r+1)) l
    have E := splitRow r l
    rw [show r-r/2 = r/2 by omega] at E
    have EE : S r l (r/2) = (∑ j ∈ range (r/2),W r l j)+W r l (r/2) := Finset.sum_range_succ _ _
    have LH := leftSum r l (r/2) (le_refl _) (by omega)
    have D : 7*S r l r ≤ 9*(M r)^l := by change 7*S r l r ≤ 9*W r l (r/2); linarith
    have J := splitRow (r+1) l
    rw [show r+1-(r+1)/2 = (r+1)/2+1 by omega] at J
    have L := lower (r+1) l ((r+1)/2)
    have D2 : 2*(M (r+1))^l ≤ S (r+1) l (r+1) := by
      change 2*W (r+1) l ((r+1)/2) ≤ _
      change S (r+1) l (r+1) = S (r+1) l ((r+1)/2)+S (r+1) l ((r+1)/2) at J
      linarith
    have mag := (div_eq_iff (mpos r).ne').mp (mEven r even)
    change M (r+1) = g*M r at mag
    have bridge : (M (r+1))^l = g^l*(M r)^l := by rw [mag,mul_pow]
    have dEst : (1+t^l)*S r l r < S (r+1) l (r+1) := by
      have h1 := mul_le_mul_of_nonneg_right D (show 0 ≤ 1+t^l by positivity)
      have h2 := mul_lt_mul_of_pos_right gap Mr
      rw [bridge] at D2
      nlinarith
    have br : B m (r+1) = t*B m r := by
      have H := Nat.choose_succ_right_eq m r
      rw [show m-r = 2*r by dsimp [m];omega] at H
      have h1 : B m (r+1)*((r:ℝ)+1) = B m r*(2*(r:ℝ)) := by unfold B;exact_mod_cast H
      dsimp [t]; field_simp; linarith
    have nb : W m l (r+1) = t^l*W m l r := by change (B m (r+1))^l = t^l*(B m r)^l;rw [br,mul_pow]
    have nstep : S m l (r+1) = S m l r +W m l (r+1) := Finset.sum_range_succ _ _
    have nEst : S m l (r+1)  ≤  (1+t^l)*S m l r := by
      have h1 := mul_le_mul_of_nonneg_left (lower m l r) (pow_nonneg tneg l)
      rw [nstep,nb]; nlinarith
    have denom : 0 < S r l r := Mr.trans_le (denLower ..)
    have denom' : 0 < S (r+1) l (r+1) := Mn.trans_le (denLower ..)
    have numer : 0 < S m l r := (pow_pos (bpos m r (by dsimp [m];omega)) l).trans_le (lower ..)
    have Xeq (n l j : ℕ) : OMA.S_arxiv_2604_14639.x n l 1 j = S n l j/S j l j := by
      simp [OMA.S_arxiv_2604_14639.x,S,W]
    rw [Xeq,Xeq,div_lt_div_iff₀ denom' denom]
    calc S m l (r+1)*S r l r  ≤  ((1+t^l)*S m l r)*S r l r := mul_le_mul_of_nonneg_right nEst denom.le
         _ = S m l r*((1+t^l)*S r l r) := by ring
         _ < _ := mul_lt_mul_of_pos_left dEst numer
  exact ⟨highTail row power hR hL,centerEvenDown row power hR hL⟩

private theorem gpProvedModes (m p : ℕ) (hm : 5 ≤ m) (hp : 0 < p)
    (high : 6*((m+3)/3) ≤ p) :
    ∃ t : ℕ, (m+3)/3 ≤ t+1 ∧ t ≤ (m+3)/3+1 ∧
      ∀ j ≤ m, j ≤ (m+3)/3+1 → j ≠ t → OMA.S_arxiv_2604_14639.x m p 1 j < OMA.S_arxiv_2604_14639.x m p 1 t := by
  apply gpWindowSelect m p (by omega) hp
  intro r hr hm' near upper
  have row : 2 ≤ r := by omega
  have big : 6*r ≤ p := by omega
  obtain ⟨⟨up,down⟩,left⟩ := centralTailLocal r p row big
  constructor
  · intro h
    exact ⟨up h.2.1,left h.2.1⟩
  · intro h
    apply down
    omega

/-- Only genuinely weighted ties remain here. -/
def H1 : Prop :=
  ∀ l a m r s : ℕ, 0 < l → 2 ≤ a → 5 ≤ m →
    (a*m+a+2)/(2*a+1) ≤ r+1 → r ≤ (a*m+a+2)/(2*a+1)+1 →
    (a*m+a+2)/(2*a+1) ≤ s+1 → s ≤ (a*m+a+2)/(2*a+1)+1 → r < s →
    (∑ i ∈ range (r+1), (r.choose i*a^i)^l) ≡
      (∑ i ∈ range (s+1), (s.choose i*a^i)^l) [MOD a^(l*(r+1))] →
    x m l a r = x m l a s →
    ∃ t : ℕ, (a*m+a+2)/(2*a+1) ≤ t+1 ∧ t ≤ (a*m+a+2)/(2*a+1)+1 ∧ x m l a r < x m l a t

/-- At unit weight the residue only the lower-power regime remains in the three-index window. -/
def H2 : Prop :=
  ∀ l m r s : ℕ, 0 < l → l < 6*((m+3)/3) → 5 ≤ m →
    (m+3)/3 ≤ r+1 → r ≤ (m+3)/3+1 → (m+3)/3 ≤ s+1 → s ≤ (m+3)/3+1 → r < s →
    x m l 1 r = x m l 1 s →
    ∃ t : ℕ, (m+3)/3 ≤ t+1 ∧ t ≤ (m+3)/3+1 ∧ x m l 1 r < x m l 1 t


theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1.H2 := by
  intro weighted remaining l a m r s hl ha hm wr1 wr2 ws1 ws2 hrs hmod he
  by_cases ha1 : a = 1
  · subst a
    have center : (1*m+1+2)/(2*1+1) = (m+3)/3 := by congr 1 <;> omega
    rw [center] at wr1 wr2 ws1 ws2 ⊢
    simp only [Nat.cast_one] at he ⊢
    change x m l 1 r = x m l 1 s at he
    change ∃ t : ℕ, (m+3)/3 ≤ t+1 ∧ t ≤ (m+3)/3+1 ∧ x m l 1 r < x m l 1 t
    by_cases covered : 6*((m+3)/3) ≤ l
    · obtain ⟨t,h1,h2,hbest⟩ := gpProvedModes m l hm hl covered
      refine ⟨t,h1,h2,?_⟩
      have rs : r ≤ m := by omega
      have ss : s ≤ m := by omega
      by_cases rt : r=t
      · have ht := hbest s ss ws2 (by omega)
        rw [←he,rt] at ht
        exact (lt_irrefl _ ht).elim
      · exact hbest r rs wr2 rt
    · exact remaining l m r s hl (by omega) hm wr1 wr2 ws1 ws2 hrs he
  · exact weighted l a m r s hl (by omega) hm wr1 wr2 ws1 ws2 hrs hmod he
end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1

