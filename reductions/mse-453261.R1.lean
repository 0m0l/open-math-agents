import OMAStatements.S_mse_453261

/-!
# A marginal frequency criterion for tan n > n

Number the continued fraction digits of π starting with a₀ = 3.
A lower convergent with even numerator works. So does the mediant with
the adjacent upper convergent when both numerators are odd and the next
lower step has length two. Thus if solutions run out, each late odd
a_{2k+3} needs an even digit ≥ 4 at position 2k+2 or 2k+4.
The two hypotheses below concern single digits only. Neither is proved.
-/

namespace OMA.R_mse_453261_R1
open Real Finset

/-- At least half of the odd-position digits starting at a₃ are odd
along arbitrarily long prefixes. -/
def H1 : Prop :=
  let a := fun i : ℕ => ⌊(fun x : ℝ => (x - ↑⌊x⌋₊)⁻¹)^[i] π⌋₊
  ∀ A : ℕ, ∃ N : ℕ, A ≤ N ∧ N ≤ 2 * ∑ k ∈ range N, (if Odd (a (2*k+3)) then 1 else 0)

/-- Eventually at most one fifth of even-position digits starting at a₂
are even and at least four. -/
def H2 : Prop :=
  let a := fun i : ℕ => ⌊(fun x : ℝ => (x - ↑⌊x⌋₊)⁻¹)^[i] π⌋₊
  ∃ A : ℕ, ∀ N : ℕ, A ≤ N →
    5 * (∑ k ∈ range N, (if Even (a (2*k+2)) ∧ 4 ≤ a (2*k+2) then 1 else 0)) ≤ N

lemma witness {p q : ℕ} (hq : 0 < q) (he : Even p) (ho : Odd q)
    (lo : 0 < π*q-p) (hi : (π*q-p)*q < 1) :
    ∃ n : ℕ, q ≤ n ∧ (n:ℝ) < tan n := by
  obtain ⟨n,rfl⟩ := he
  push_cast at lo hi
  let d : ℝ := π*q/2-n
  have dp : 0 < d := by dsimp [d]; linarith
  have dq : d*q < 1/2 := by dsimp [d]; linarith
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have small : d < 1/2 := by nlinarith
  have big : (q:ℝ) ≤ n := by
    have : 3*(q:ℝ) < π*q := by gcongr; exact pi_gt_three
    dsimp [d] at small
    linarith
  refine ⟨n,by exact_mod_cast big,?_⟩
  have good : (n:ℝ) * sin d < cos d := by
    have b := mul_lt_mul_of_pos_left dq pi_pos
    have e : (n:ℝ)*d+d^2 = π*(d*q)/2 := by dsimp [d]; ring
    nlinarith [pi_lt_four, one_sub_sq_div_two_le_cos (x:=d),
      mul_le_mul_of_nonneg_left (sin_lt dp).le (Nat.cast_nonneg (α:=ℝ) n)]
  have hs : 0 < sin d := sin_pos_of_pos_of_lt_pi dp (by linarith [pi_gt_three])
  obtain ⟨j,hj⟩ := ho
  have e : tan n = (tan d)⁻¹ := by
    have z : (n:ℝ) = π/2-d+j*π := by dsimp [d]; rw [hj]; push_cast; ring
    conv_lhs => rw [z,tan_add_nat_mul_pi,tan_pi_div_two_sub]
  rw [e,tan_eq_sin_div_cos,inv_div]
  exact (lt_div_iff₀ hs).mpr good

lemma digits (X : ℕ → ℝ) (h0 : X 0 = π)
    (step : ∀ i, X (i+1) = (X i - ↑⌊X i⌋₊)⁻¹) (i : ℕ) :
    Irrational (X i) ∧ 1 < X i := by
  induction i with
  | zero => rw [h0]; exact ⟨irrational_pi,by linarith [pi_gt_three]⟩
  | succ i ih =>
    rw [step]
    have h := ih.1.sub_natCast ⌊X i⌋₊
    have pos : 0 < X i - ↑⌊X i⌋₊ :=
      lt_of_le_of_ne (sub_nonneg.mpr (Nat.floor_le (by linarith [ih.2]))) h.ne_zero.symm
    exact ⟨h.inv, (one_lt_inv₀ pos).mpr (by linarith [Nat.lt_floor_add_one (X i)])⟩

lemma digitStep {x y u v : ℝ} {a : ℕ} (hx : 1 < x) (hy : 1 < y)
    (a0 : a = ⌊x⌋₊) (e : y = (x - ↑a)⁻¹) (hu : 0 < u) (hv : v = x*u) :
    1 ≤ a ∧ 0 < v - a*u ∧ u = y*(v-a*u) := by
  have nz : x - ↑a ≠ 0 := by intro z; rw [z,inv_zero] at e; linarith
  have h : 0 < x - ↑a := lt_of_le_of_ne
    (sub_nonneg.mpr (by rw [a0]; exact Nat.floor_le (by linarith))) nz.symm
  rw [hv,← sub_mul]
  exact ⟨by rw [a0]; exact Nat.le_floor (by simpa using hx.le), mul_pos h hu,
    by rw [e,inv_mul_cancel_left₀ nz]⟩

lemma advance (X : ℕ → ℝ) (h : ∀ i, 1 < X i)
    (e : ∀ i, X (i+1) = (X i - ↑⌊X i⌋₊)⁻¹)
    (j p q r s : ℕ) (qs : 0 < q ∧ q ≤ s) (det : r*q = p*s+1)
    (u : 0 < (r:ℝ)-π*s) (v : π*q-p = X j*(r-π*s)) :
    let b := ⌊X j⌋₊
    let c := ⌊X (j+1)⌋₊
    let P := p+b*r
    let Q := q+b*s
    let R := r+c*P
    let S := s+c*Q
    q < Q ∧ Q ≤ S ∧ R*Q = P*S+1 ∧ 0 < (R:ℝ)-π*S ∧
      π*Q-P = X (j+2)*(R-π*S) := by
  dsimp only
  obtain ⟨b,w,z⟩ := digitStep (h j) (h (j+1)) rfl (e j) u v
  obtain ⟨c,w',z'⟩ := digitStep (h (j+1)) (h (j+2)) rfl (e (j+1)) w z
  refine ⟨by nlinarith [qs.1,qs.2],by nlinarith [Nat.mul_le_mul_right (q+⌊X j⌋₊*s) c],
    ?_,?_,?_⟩
  · nlinarith only [det]
  · push_cast; linarith only [w']
  · push_cast; linarith only [z']

lemma upper (X : ℕ → ℝ) (h0 : X 0 = π) (h : ∀ i, 1 < X i)
    (e : ∀ i, X (i+1) = (X i - ↑⌊X i⌋₊)⁻¹) (k : ℕ) :
    ∃ p q r s : ℕ, k < q ∧ q ≤ s ∧ r*q = p*s+1 ∧
      0 < (r:ℝ)-π*s ∧ π*q-p = X (2*k+2)*(r-π*s) := by
  induction k with
  | zero =>
    have f : ⌊X 0⌋₊ = 3 := by
      rw [h0]; exact Nat.floor_eq_iff (by positivity) |>.mpr (by norm_num; exact ⟨pi_gt_three.le,pi_lt_four⟩)
    obtain ⟨_,w,z⟩ := digitStep (h 0) (h 1) f.symm (by rw [e 0,f])
      (show (0:ℝ) < 1 by norm_num) (show X 0 = X 0 * 1 by ring)
    obtain ⟨a,w',z'⟩ := digitStep (h 1) (h 2) rfl (e 1) w z
    refine ⟨3,1,1+⌊X 1⌋₊*3,⌊X 1⌋₊,by decide,a,by ring,?_,?_⟩
    · rw [h0] at w'; push_cast at *; linarith only [w']
    · change π * ↑(1:ℕ) - ↑(3:ℕ) = X 2 * _
      rw [h0] at z'; push_cast at *; linarith only [z']
  | succ k ih =>
    obtain ⟨p,q,r,s,hq,qs,d,u,v⟩ := ih
    obtain ⟨l,m,n,o,g⟩ := advance X h e (2*k+2) p q r s ⟨by omega,qs⟩ d u v
    rw [show 2*(k+1)+2 = 2*k+2+2 by omega]
    exact ⟨_,_,_,_,lt_of_le_of_lt hq l,m,n,o,g⟩

lemma parity (M : ℕ) (stop : ∀ n : ℕ, 0 < n → (n:ℝ) < tan n → n ≤ M)
    (p q r s : ℕ) (mq : M < q) (d : r*q = p*s+1)
    (l : 0 < π*q-p) (err : (π*q-p)*q < 1) : Odd p := by
  rw [← Nat.not_even_iff_odd]
  intro ep
  have oq : Odd q := by
    rw [← Nat.not_even_iff_odd]
    intro eq
    have a := eq.mul_left r
    rw [d] at a
    exact (Nat.not_even_iff_odd.mpr ((ep.mul_right s).add_one)) a
  obtain ⟨n,hn,t⟩ := witness (by omega) ep oq l err
  have := stop n (by omega) t
  omega

lemma forced (M : ℕ) (stop : ∀ n : ℕ, 0 < n → (n:ℝ) < tan n → n ≤ M)
    (p q r s : ℕ) (mq : M < q) (qs : q ≤ s) (d : r*q = p*s+1)
    (u : 0 < (r:ℝ)-π*s) {x : ℝ} (hx : 1 < x) (v : π*q-p = x*(r-π*s))
    (ok : ¬ (Even ⌊x⌋₊ ∧ 4 ≤ ⌊x⌋₊)) : Odd p ∧ Even r := by
  have de : (r:ℝ)*q = p*s+1 := by exact_mod_cast d
  have qs' : (q:ℝ) ≤ s := by exact_mod_cast qs
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have l : (r:ℝ)-π*s < π*q-p := by nlinarith
  have a := parity M stop p q r s mq d (u.trans l)
    (by nlinarith only [de,mul_le_mul_of_nonneg_left qs' (u.trans l).le,mul_pos u qp])
  refine ⟨a,?_⟩
  by_contra nr
  have orr := Nat.not_even_iff_odd.mp nr
  by_cases b : Even ⌊x⌋₊
  · have two : ⌊x⌋₊ = 2 := by
      have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx.le)
      have lt : ¬ 4 ≤ ⌊x⌋₊ := fun hh => ok ⟨b,hh⟩
      have ev := Nat.even_iff.mp b
      omega
    have xt : x < 3 := by have := Nat.lt_floor_add_one x; rw [two] at this; norm_num at this; linarith
    have bnd : π*q-p < 3*(r-π*s) := by nlinarith
    have hit := parity M stop (p+r) (q+s) r s (by omega) (by nlinarith only [d])
      (by push_cast; linarith) (by
        push_cast
        nlinarith only [de,mul_lt_mul_of_pos_right bnd qp,mul_le_mul_of_nonneg_left qs' u.le])
    exact (Nat.not_even_iff_odd.mpr hit) (a.add_odd orr)
  · let b' := ⌊x⌋₊
    have qpN : 0 < q := by omega
    have xpos : (b':ℝ) < x := by
      have le : (b':ℝ) ≤ x := Nat.floor_le (by linarith)
      by_contra! e
      have eq := le.antisymm e
      have : π*(↑(q+b'*s:ℕ)) = ↑(p+b'*r:ℕ) := by push_cast; rw [← eq] at v; linarith
      exact (irrational_pi.ne_rational (p+b'*r) (q+b'*s)) ((eq_div_iff (by positivity)).mpr this)
    have xlt : x < (b':ℝ)+1 := Nat.lt_floor_add_one x
    have pos : 0 < π*↑(q+b'*s:ℕ) - ↑(p+b'*r:ℕ) := by push_cast; nlinarith
    have small : π*↑(q+b'*s:ℕ) - ↑(p+b'*r:ℕ) < r-π*s := by push_cast; nlinarith
    have det : r*(q+b'*s) = (p+b'*r)*s+1 := by nlinarith only [d]
    have det' : (r:ℝ)*↑(q+b'*s:ℕ) = ↑(p+b'*r:ℕ)*s+1 := by exact_mod_cast det
    have hit := parity M stop _ _ _ _ (show M < q+b'*s by omega) det pos (by
      nlinarith only [det',mul_lt_mul_of_pos_right small
        (show 0 < (↑(q+b'*s:ℕ):ℝ) by positivity), mul_nonneg pos.le (Nat.cast_nonneg s)])
    exact (Nat.not_even_iff_odd.mpr hit) (a.add_odd ((Nat.not_even_iff_odd.mp b).mul orr))

lemma adjacent (M : ℕ) (stop : ∀ n : ℕ, 0 < n → (n:ℝ) < tan n → n ≤ M)
    (X : ℕ → ℝ) (h0 : X 0 = π) (h : ∀ i, 1 < X i)
    (e : ∀ i, X (i+1) = (X i - ↑⌊X i⌋₊)⁻¹) (k : ℕ) (km : M ≤ k)
    (odd : Odd ⌊X (2*k+3)⌋₊) :
    (Even ⌊X (2*k+2)⌋₊ ∧ 4 ≤ ⌊X (2*k+2)⌋₊) ∨
    (Even ⌊X (2*(k+1)+2)⌋₊ ∧ 4 ≤ ⌊X (2*(k+1)+2)⌋₊) := by
  by_contra! no
  obtain ⟨p,q,r,s,hq,qs,d,u,v⟩ := upper X h0 h e k
  obtain ⟨l,m,n,o,g⟩ := advance X h e (2*k+2) p q r s ⟨by omega,qs⟩ d u v
  have er := (forced M stop p q r s (by omega) qs d u (h _) v
    (fun z => (no.1 z.1).not_ge z.2)).2
  rw [show 2*(k+1)+2 = 2*k+2+2 by omega] at no
  obtain ⟨op,ev⟩ := forced M stop _ _ _ _ (lt_trans (km.trans_lt hq) l) m n o (h _) g
    (fun z => (no.2 z.1).not_ge z.2)
  exact (Nat.not_even_iff_odd.mpr (er.add_odd (odd.mul op))) ev

theorem main : H1 → H2 → type_of% @OMA.S_mse_453261.main := by
  intro h1 h2 fin
  obtain ⟨M,hM⟩ := fin.bddAbove
  have stop : ∀ n : ℕ, 0 < n → (n:ℝ) < tan n → n ≤ M := fun _ a b => hM ⟨a,b⟩
  let X := fun i : ℕ => (fun x : ℝ => (x - ↑⌊x⌋₊)⁻¹)^[i] π
  have step : ∀ i, X (i+1) = (X i - ↑⌊X i⌋₊)⁻¹ :=
    fun i => Function.iterate_succ_apply' _ i π
  have gt : ∀ i, 1 < X i := fun i => (digits X rfl step i).2
  let f := fun k : ℕ => if Odd ⌊X (2*k+3)⌋₊ then (1:ℕ) else 0
  let g := fun k : ℕ => if Even ⌊X (2*k+2)⌋₊ ∧ 4 ≤ ⌊X (2*k+2)⌋₊ then (1:ℕ) else 0
  obtain ⟨A,hA⟩ := h2
  obtain ⟨N,hN,left⟩ := h1 (A+10*M+10)
  have right : 5 * ∑ k ∈ range (N+1), g k ≤ N+1 := hA _ (by omega)
  change N ≤ 2 * ∑ k ∈ range N, f k at left
  have point (k : ℕ) : f k ≤ (if k < M then 1 else 0) + (g k + g (k+1)) := by
    dsimp [f,g]
    by_cases a : Odd ⌊X (2*k+3)⌋₊
    · rw [if_pos a]
      by_cases b : k < M
      · rw [if_pos b]; omega
      rcases adjacent M stop X rfl gt step k (by omega) a with h|h
      · rw [if_pos h]; omega
      · rw [if_pos h]; omega
    · rw [if_neg a]; omega
  have total := sum_le_sum (s := range N) (fun k _ => point k)
  rw [sum_add_distrib,sum_add_distrib] at total
  have small : ((range N).filter (fun k => k < M)).card ≤ M :=
    (card_le_card (show (range N).filter (fun k => k < M) ⊆ range M from
      fun _ hk => mem_range.mpr (mem_filter.mp hk).2)).trans_eq (card_range M)
  have cut : (∑ k ∈ range N, if k < M then (1:ℕ) else 0) ≤ M := by
    rw [← sum_filter]
    simpa using small
  have r1 := sum_range_succ g N
  have r2 := sum_range_succ' g N
  omega

end OMA.R_mse_453261_R1
