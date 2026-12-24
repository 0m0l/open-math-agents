import OMAReductions.R_oeis_a154285_R1

-- Reduction oeis-a154285.R1.H2.R1 of step oeis-a154285.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a154285_R1_H2_R1


-- Sift the ordered Lucas pairs before imposing primality. The periods
-- modulo 30 and 14 divide 24 and 48 respectively. Each aligned block
-- of 12 by 12 contributes ≥8 pairs for even n and ≥16 for odd n.
-- The two estimates below would in fact give logarithmic growth.
open Finset OMA.S_oeis_a154285

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
lemma table30 (i j n : ℕ) : 15*(1+n%2) ≤ (∑ s ∈ range 12,∑ t ∈ range 12,
      (fun n x y : ℕ => if x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧ n%5 ≠ (x+y)%5 then (1:ℕ) else 0) n (lucas (12*i+s)) (lucas (12*j+t))) := by
  let V : List ℕ := [2, 1, 3, 4, 7, 11, 18, 29, 17, 16, 3, 19, 22, 11, 3, 14, 17, 1, 18, 19, 7, 26, 3, 29]
  let g := (fun n x y : ℕ => if x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧ n%5 ≠ (x+y)%5 then (1:ℕ) else 0)
  have tab : ∀ a b : Fin 2, ∀ r : Fin 30, 15*(1+r.val%2) ≤ (∑ s ∈ range 12,∑ t ∈ range 12,
      g r.val (V.getD (12*a.val+s) 0) (V.getD (12*b.val+t) 0)) := by
    unfold V g
    decide +kernel
  have period (k : ℕ) : lucas k % 30 = V.getD (k%24) 0 := by
    have cyc : ∀ r : Fin 24,
        (V.getD ((r.val+1)%24) 0 + V.getD r.val 0)%30 = V.getD ((r.val+2)%24) 0 := by
      unfold V
      decide +kernel
    induction k using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more k ih ih' =>
      rw [lucas,Nat.add_mod,ih',ih]
      have h := cyc ⟨k%24,by omega⟩
      simp only at h
      rwa [show (k%24+1)%24 = (k+1)%24 by omega,
        show (k%24+2)%24 = (k+2)%24 by omega] at h
  have val (a k : ℕ) (hk : k < 12) :
      V.getD (12*(a%2)+k) 0 = lucas (12*a+k) % 30 := by
    rw [period,show (12*a+k)%24=12*(a%2)+k by omega]
  have reduce (x y : ℕ) : g (n%30) (x%30) (y%30) = g n x y := by
    dsimp [g]
    split_ifs <;> omega
  have h := tab ⟨i%2,by omega⟩ ⟨j%2,by omega⟩ ⟨n%30,by omega⟩
  simp only [show n%30%2=n%2 by omega] at h
  have he : (∑ s ∈ range 12,∑ t ∈ range 12,
      g (n%30) (V.getD (12*(i%2)+s) 0) (V.getD (12*(j%2)+t) 0)) =
      ∑ s ∈ range 12,∑ t ∈ range 12,g n (lucas (12*i+s)) (lucas (12*j+t)) := by
    refine sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
    rw [val _ _ (mem_range.mp hs),val _ _ (mem_range.mp ht),reduce]
  rw [he] at h
  exact h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
lemma table7 (i j n : ℕ) : (∑ s ∈ range 12,∑ t ∈ range 12,
      (fun n x y : ℕ => if x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%7 = (x+y)%7 then (1:ℕ) else 0) n (lucas (12*i+s)) (lucas (12*j+t))) ≤ 7*(1+n%2) := by
  let V : List ℕ := [2, 1, 3, 4, 7, 11, 4, 1, 5, 6, 11, 3, 0, 3, 3, 6, 9, 1, 10, 11, 7, 4, 11, 1, 12, 13, 11, 10, 7, 3, 10, 13, 9, 8, 3, 11, 0, 11, 11, 8, 5, 13, 4, 3, 7, 10, 3, 13]
  let g := (fun n x y : ℕ => if x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%7 = (x+y)%7 then (1:ℕ) else 0)
  have tab : ∀ a b : Fin 4, ∀ r : Fin 14, (∑ s ∈ range 12,∑ t ∈ range 12,
      g r.val (V.getD (12*a.val+s) 0) (V.getD (12*b.val+t) 0)) ≤ 7*(1+r.val%2) := by
    unfold V g
    decide +kernel
  have period (k : ℕ) : lucas k % 14 = V.getD (k%48) 0 := by
    have cyc : ∀ r : Fin 48,
        (V.getD ((r.val+1)%48) 0 + V.getD r.val 0)%14 = V.getD ((r.val+2)%48) 0 := by
      unfold V
      decide +kernel
    induction k using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more k ih ih' =>
      rw [lucas,Nat.add_mod,ih',ih]
      have h := cyc ⟨k%48,by omega⟩
      simp only at h
      rwa [show (k%48+1)%48 = (k+1)%48 by omega,
        show (k%48+2)%48 = (k+2)%48 by omega] at h
  have val (a k : ℕ) (hk : k < 12) :
      V.getD (12*(a%4)+k) 0 = lucas (12*a+k) % 14 := by
    rw [period,show (12*a+k)%48=12*(a%4)+k by omega]
  have reduce (x y : ℕ) : g (n%14) (x%14) (y%14) = g n x y := by
    dsimp [g]
    split_ifs <;> omega
  have h := tab ⟨i%4,by omega⟩ ⟨j%4,by omega⟩ ⟨n%14,by omega⟩
  simp only [show n%14%2=n%2 by omega] at h
  have he : (∑ s ∈ range 12,∑ t ∈ range 12,
      g (n%14) (V.getD (12*(i%4)+s) 0) (V.getD (12*(j%4)+t) 0)) =
      ∑ s ∈ range 12,∑ t ∈ range 12,g n (lucas (12*i+s)) (lucas (12*j+t)) := by
    refine sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
    rw [val _ _ (mem_range.mp hs),val _ _ (mem_range.mp ht),reduce]
  rw [he] at h
  exact h

lemma block (i j n : ℕ) :
    8*(1+n%2) ≤ ∑ s ∈ range 12,∑ t ∈ range 12,
      let x := lucas (12*i+s)
      let y := lucas (12*j+t)
      if x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧ n%5 ≠ (x+y)%5 ∧ n%7 ≠ (x+y)%7
      then (1:ℕ) else 0 := by
  let P (x y : ℕ) := x%2=1 ∧ n%2 ≠ (x+y)%2
  let f (x y : ℕ) := if P x y ∧ n%3 ≠ (x+y)%3 ∧ n%5 ≠ (x+y)%5 then 1 else 0
  let g (x y : ℕ) := if P x y ∧ n%7 = (x+y)%7 then 1 else 0
  let h (x y : ℕ) := if x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧ n%5 ≠ (x+y)%5 ∧ n%7 ≠ (x+y)%7
    then 1 else 0
  let S (a : ℕ → ℕ → ℕ) := ∑ s ∈ range 12,∑ t ∈ range 12,a (lucas (12*i+s)) (lucas (12*j+t))
  have hf : 15*(1+n%2) ≤ S f := by simpa only [S,f,P,and_assoc] using table30 i j n
  have hg : S g ≤ 7*(1+n%2) := by simpa only [S,g,P,and_assoc] using table7 i j n
  have hh : S f ≤ S h + S g := by
    unfold S
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro s _
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro t _
    unfold f h g P
    split_ifs <;> omega
  change 8*(1+n%2) ≤ S h
  omega

lemma divideSum (m : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (12*m),f j = ∑ i ∈ range m,∑ s ∈ range 12,f (12*i+s) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ _ m]

lemma boxes (m n : ℕ) (w : ℕ → ℕ → ℕ)
    (hw : ∀ i < m, ∀ j < m, 8*(1+n%2) ≤ ∑ s ∈ range 12,∑ t ∈ range 12,w (12*i+s) (12*j+t))
    (hl : 12*m ≤ n) :
    8*(1+n%2)*m^2 ≤ ∑ i ∈ range n,∑ j ∈ range n,w i j := by
  calc
    _ = ∑ _i ∈ range m,∑ _j ∈ range m,8*(1+n%2) := by simp;ring
    _ ≤ ∑ i ∈ range m,∑ j ∈ range m,∑ s ∈ range 12,∑ t ∈ range 12,w (12*i+s) (12*j+t) :=
      sum_le_sum (fun i hi => sum_le_sum (fun j hj => hw i (mem_range.mp hi) j (mem_range.mp hj)))
    _ = ∑ i ∈ range (12*m),∑ j ∈ range (12*m),w i j := by
      rw [divideSum]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun s _ => (divideSum m (w (12*i+s))).symm
    _ ≤ _ := (sum_le_sum (fun i _ => sum_le_sum_of_subset (f:=w i) (range_mono hl))).trans
      (sum_le_sum_of_subset (range_mono hl))

lemma lucas_bound (k : ℕ) : lucas (k+2) ≤ 3*2^k := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih ih' =>
    rw [lucas,pow_succ]
    rw [pow_succ] at ih'
    rw [pow_succ]
    rw [show k+2+1=k+1+2 by omega]
    omega

lemma lucas_range {k i n : ℕ} (h : 12*k ≤ n.log2) (hi : i < 12*k) :
    8 * lucas i ≤ 3*n := by
  have hp := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
    (Nat.log2_self_le (n:=n) (by intro he;subst n;norm_num at h;omega))
  have hn : 2^12 ≤ n := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) hp
  rcases i with _|_|i
  · simp [lucas];omega
  · simp [lucas];omega
  have ht : 2^(i+3) ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans hp
  rw [pow_add] at ht
  have := lucas_bound i
  change 8 * lucas (i+2) ≤ 3*n
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma firstPair (n : ℕ) :
    ∃ s t : ℕ, s < 6 ∧ t < 6 ∧
      let x := lucas s
      let y := lucas t
      x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧ n%5 ≠ (x+y)%5 ∧ n%7 ≠ (x+y)%7 := by
  have h : ∀ r : Fin 210, ∃ s t : Fin 6,
      let x := lucas s.val
      let y := lucas t.val
      x%2=1 ∧ r.val%2 ≠ (x+y)%2 ∧ r.val%3 ≠ (x+y)%3 ∧ r.val%5 ≠ (x+y)%5 ∧
        r.val%7 ≠ (x+y)%7 := by decide +kernel
  obtain ⟨s,t,hs⟩ := h ⟨n%210,by omega⟩
  refine ⟨s.val,t.val,s.isLt,t.isLt,?_⟩
  dsimp only at hs ⊢
  omega

lemma mass {n : ℕ} (hn : 300 < n) :
    let W := (range n ×ˢ range n).filter fun a =>
      let x := lucas a.1
      let y := lucas a.2
      x+y+11 ≤ n ∧ x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧
        n%5 ≠ (x+y)%5 ∧ n%7 ≠ (x+y)%7
    0 < W.card ∧ 8*(1+n%2)*(n.log2/12)^2 ≤ W.card := by
  intro W
  constructor
  · obtain ⟨s,t,hs,ht,h⟩ := firstPair n
    have h₀ : ∀ i : Fin 6, lucas i.val ≤ 11 := by decide
    have h₁ : lucas s ≤ 11 := h₀ ⟨s,hs⟩
    have h₂ : lucas t ≤ 11 := h₀ ⟨t,ht⟩
    exact card_pos.mpr ⟨(s,t),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩,by
        dsimp only; exact ⟨by omega,h⟩⟩⟩
  let f (i j : ℕ) :=
    let x := lucas i
    let y := lucas j
    if x+y+11 ≤ n ∧ x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧
      n%5 ≠ (x+y)%5 ∧ n%7 ≠ (x+y)%7 then 1 else 0
  have cardeq : #W = ∑ i ∈ range n,∑ j ∈ range n,f i j := by
    rw [← sum_product']
    unfold f W
    rw [sum_boole,Nat.cast_id]
  rw [cardeq]
  have hk : 12*(n.log2/12) ≤ n.log2 := by omega
  refine boxes _ _ f ?_ (hk.trans (by rw [Nat.log2_eq_log_two];exact Nat.log_le_self _ _))
  intro i hi j hj
  apply (block i j n).trans
  refine sum_le_sum fun s hs => sum_le_sum fun t ht => ?_
  have ht' := mem_range.mp ht
  have hs' := mem_range.mp hs
  have le1 := lucas_range (i:=12*i+s) hk (by omega)
  have le2 := lucas_range (i:=12*j+t) hk (by omega)
  have l : lucas (12*i+s) + lucas (12*j+t) + 11 ≤ n := by omega
  simp only [f,l,true_and,le_refl]

-- Least-factor argument adapted from @perturbedmuffin, OeisA227923.conjecture_3.R2.
theorem cofactor_prime_of_rough_composite {m : ℕ} (hm : 1 < m)
    (hrough : m < m.minFac ^ 3) (hnp : ¬m.Prime) : (m / m.minFac).Prime := by
  let r := m.minFac
  let v := m / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hprod : r * v = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hv : 1 < v := by
    by_contra hv
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (le_of_not_gt hv) with hzero | hone
    · rw [hzero, mul_zero] at hprod
      omega
    · rw [hone, mul_one] at hprod
      exact hnp (hprod ▸ hr)
  change v.Prime
  by_contra hnv
  have hvd : v.minFac ∣ m :=
    (Nat.minFac_dvd v).trans (hprod ▸ dvd_mul_left v r)
  have hsmall : r ≤ v.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hv.ne').two_le hvd
  have hsq : r ^ 2 ≤ v := (Nat.pow_le_pow_left hsmall 2).trans
    (Nat.minFac_sq_le_self (by omega) hnv)
  have hcube : r ^ 3 ≤ m := by
    calc
      r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * v := Nat.mul_le_mul_left r hsq
      _ = m := hprod
  exact (not_le_of_gt hrough) hcube

-- Loss from the wheel to the cube-root sieve.
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 300 < n →
    let p (a : ℕ × ℕ) := n-(lucas a.1+lucas a.2)
    let W := (range n ×ˢ range n).filter fun a =>
      let x := lucas a.1
      let y := lucas a.2
      x+y+11 ≤ n ∧ x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧
        n%5 ≠ (x+y)%5 ∧ n%7 ≠ (x+y)%7
    let R := W.filter fun a => p a < (p a).minFac ^ 3
    W.card ≤ C*(n.log2+1)*R.card

-- A uniform upper bound below one for the fraction of semiprimes.
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, 300 < n →
    let p (a : ℕ × ℕ) := n-(lucas a.1+lucas a.2)
    let W := (range n ×ˢ range n).filter fun a =>
      let x := lucas a.1
      let y := lucas a.2
      x+y+11 ≤ n ∧ x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧
        n%5 ≠ (x+y)%5 ∧ n%7 ≠ (x+y)%7
    let R := W.filter fun a => p a < (p a).minFac ^ 3
    (D+1)*(R.filter fun a => (p a / (p a).minFac).Prime).card ≤ D*R.card

-- Quantitative conclusion, including a positive count below the first full block.
lemma many (h₁ : H1) (h₂ : H2) :
    ∃ K : ℕ, ∀ n : ℕ, 300 < n →
    let p (a : ℕ × ℕ) := n-(lucas a.1+lucas a.2)
    let W := (range n ×ˢ range n).filter fun a =>
      let x := lucas a.1
      let y := lucas a.2
      x+y+11 ≤ n ∧ x%2=1 ∧ n%2 ≠ (x+y)%2 ∧ n%3 ≠ (x+y)%3 ∧
        n%5 ≠ (x+y)%5 ∧ n%7 ≠ (x+y)%7
    let R := W.filter fun a => p a < (p a).minFac ^ 3
    let count := (R.filter fun a => (p a).Prime).card
    0 < count ∧ 8*(1+n%2)*(n.log2/12)^2 ≤ K*(n.log2+1)*count := by
  obtain ⟨C,hC⟩ := h₁
  obtain ⟨D,hD⟩ := h₂
  refine ⟨C*(D+1),?_⟩
  intro n hn p W R count
  have h₀ : W.card ≤ C*(n.log2+1)*R.card := hC n hn
  let bad (a : ℕ × ℕ) := (p a / (p a).minFac).Prime
  have h₃ : (D+1)*(R.filter bad).card ≤ D*R.card := hD n hn
  have sub : (R.filter fun a => ¬bad a) ⊆ R.filter fun a => (p a).Prime := by
    intro a ha
    obtain ⟨ha,nh⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨ha,?_⟩
    obtain ⟨wa,rough⟩ := mem_filter.mp ha
    have hl : lucas a.1+lucas a.2+11≤n := (mem_filter.mp wa).2.1
    have hp : 1 < p a := by unfold p;omega
    exact Classical.byContradiction fun h => nh (cofactor_prime_of_rough_composite hp rough h)
  have le : R.card ≤ (D+1)*count := by
    have hl : (R.filter fun a => ¬bad a).card ≤ count := card_le_card sub
    have hh := Nat.mul_le_mul_left (D+1) hl
    have eq := card_filter_add_card_filter_not (s:=R) bad
    have hsum := Nat.add_le_add h₃ hh
    rw [← Nat.mul_add,eq,add_mul,one_mul] at hsum
    omega
  have bound : W.card ≤ C*(D+1)*(n.log2+1)*count := by
    apply h₀.trans
    exact (Nat.mul_le_mul_left (C*(n.log2+1)) le).trans (le_of_eq (by ring))
  obtain ⟨hpos,hmass⟩ := mass hn
  change 0 < W.card at hpos
  refine ⟨?_,hmass.trans bound⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,mul_zero] at bound
  omega

theorem main : H1 → H2 → OMA.R_oeis_a154285_R1.H2 := by
  intro h₁ h₂ n hn _
  obtain ⟨K,hK⟩ := many h₁ h₂
  have h := (hK n hn).1
  obtain ⟨⟨s,t⟩,ha⟩ := card_pos.mp h
  obtain ⟨ha,hp⟩ := mem_filter.mp ha
  obtain ⟨hw,_⟩ := mem_filter.mp ha
  obtain ⟨hle,odd,ne,_⟩ := (mem_filter.mp hw).2
  dsimp only at hle odd ne hp
  refine ⟨n-(lucas s+lucas t),s,t,hp,?_,Or.inl (Nat.odd_iff.mpr odd),?_⟩
  · rw [Nat.odd_iff]; omega
  omega

end OMA.R_oeis_a154285_R1_H2_R1
