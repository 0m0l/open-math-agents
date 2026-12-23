import OMAReductions.R_oeis_a355148_R1

open OMA.S_oeis_a355148

private theorem middle (c : List ℕ) (z : ℕ) (hc : c.length = 5)
    (hr : c.reverse = c) (hb : ∀ i ∈ c, i < 10) (hz : z < 10) (k : ℕ) :
    ∃ m : List ℕ, m.length = 6*k+5 ∧ m.reverse = m ∧ (∀ i ∈ m, i < 10) ∧
      999999 * Nat.ofDigits 10 m + (Nat.ofDigits 10 c + 100000*z) =
        (1000000 * Nat.ofDigits 10 c + 100000*z) * 10^(6*k) ∧
      (m ++ [z]) ++ c = c ++ [z] ++ m := by
  induction k with
  | zero =>
    refine ⟨c, by simpa using hc, hr, hb, by ring, rfl⟩
  | succ k ih =>
    obtain ⟨m,hl,hrm,hm,he,hs⟩ := ih
    refine ⟨c ++ [z] ++ m, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hl,hc]; omega
    · simp only [List.reverse_append, hrm, hr, List.reverse_singleton]
      simpa only [List.append_assoc] using hs
    · simp only [List.mem_append, List.mem_singleton]
      rintro i ((h|rfl)|h)
      · exact hb _ h
      · exact hz
      · exact hm _ h
    · rw [Nat.ofDigits_append, Nat.ofDigits_append, List.length_append, hc,
        List.length_singleton, Nat.ofDigits_singleton, Nat.mul_succ, pow_add]
      linear_combination 1000000 * he
    · simpa only [List.append_assoc] using
        congrArg (fun l => (c ++ [z]) ++ l) hs

private theorem block (a b u v w z k : ℕ) (ha : 0 < a) (ha' : a < 10)
    (hb : b < 10) (hu : u < 10) (hv : v < 10) (hw : w < 10) (hz : z < 10) :
    ∃ P : ℕ, IsDPal (6*k+9) P ∧
      99999900*P + 10000*(u+10*(v+10*(w+10*(v+10*u)))+100000*z) =
      (999999*(10*a+b)+10*(u+10*(v+10*(w+10*(v+10*u))))+z)*10^(6*k+9) +
        99999900*(a+10*b) := by
  obtain ⟨m,hl,hr,hm,he,_⟩ := middle [u,v,w,v,u] z rfl rfl
    (by simp [hu,hv,hw]) hz k
  let L := [a,b] ++ m ++ [b,a]
  have dag : Nat.digits 10 (Nat.ofDigits 10 L) = L := by
    refine Nat.digits_ofDigits _ (by decide) _ ?_ ?_
    · simp [L,ha',hb]
      rintro i (hi|rfl|rfl)
      · exact hm i hi
      · exact hb
      · exact ha'
    · intro h
      simp [L,ha.ne']
  refine ⟨Nat.ofDigits 10 L, ?_, ?_⟩
  · unfold IsDPal
    rw [dag]
    constructor
    · simp [L,hl]
    · simp [L,hr]
  · unfold L
    rw [Nat.ofDigits_append, Nat.ofDigits_append, List.length_append, hl]
    simp only [List.length_cons, List.length_nil, Nat.ofDigits_cons, Nat.ofDigits_nil,
      add_zero, mul_zero] at he ⊢
    rw [show 2+(6*k+5) = 6*k+7 by omega, pow_add, pow_add]
    linear_combination 10000 * he

private theorem bounds {d P : ℕ} (hd : 1 ≤ d) (hp : IsDPal d P) :
    10^(d-1) ≤ P ∧ P < 10^d := by
  rw [← Nat.lt_digits_length_iff (by decide : 1 < 10),
    ← Nat.digits_length_le_iff (by decide : 1 < 10), hp.1]
  omega

private theorem member {d P Q N : ℕ} (hd : 1 ≤ d) (hp : IsDPal d P)
    (hq : IsDPal d Q) (le : P ≤ Q) (eq : P*Q = N) :
    (P,Q) ∈ decomps d N := by
  obtain ⟨a,b⟩ := bounds hd hp
  obtain ⟨c,e⟩ := bounds hd hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
    ⟨a,by dsimp; omega⟩, Finset.mem_Icc.mpr ⟨c,by dsimp; omega⟩⟩, le,hp,hq,eq⟩

private theorem concat {d H L : ℕ} (hd : 1 ≤ d) (hh : IsDPal d H) (hl : IsDPal d L) :
    IsConcat d (L+10^d*H) := by
  obtain ⟨h,u⟩ := bounds hd hh
  have v := (bounds hd hl).2
  refine ⟨hd, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Nat.digits_length_le_iff (by decide : 1 < 10), two_mul, pow_add]
      exact lt_of_lt_of_le (Nat.add_lt_add_right v _) (by
        rw [add_comm, ← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ u)
    · have lo : 2*d-1 < (Nat.digits 10 (L+10^d*H)).length := by
        rw [Nat.lt_digits_length_iff (by decide : 1 < 10),
          show 2*d-1 = d+(d-1) by omega, pow_add]
        exact le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_left _ _)
      omega
  · rwa [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt v, zero_add]
  · rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v]

private theorem arith (x P Q R S H L : ℕ) (bigx : 1000 ≤ x)
    (ep : 99999900 * P + 660660000 = 60660600 * x + 599999400)
    (eq : 99999900 * Q + 606060000 = 63605997 * x + 3599996400)
    (er : 99999900 * R + 990990000 = 90990900 * x + 899999100)
    (es : 99999900 * S + 404040000 = 42403998 * x + 2399997600)
    (eh : 99999900 * H + 6583850000 = 38583818 * x + 8299991700)
    (el : 99999900 * L + 3416140000 = 61416082 * x + 1599998400) :
    x ≤ L+x*H ∧ 1098900*(L+x*H) = 202*(x-1)*(2099*x+98800) ∧
    P*Q = L+x*H ∧ S*R = L+x*H ∧ P ≤ Q ∧ S ≤ R ∧ P ≠ S := by
  have xm : x-1+1 = x := Nat.sub_add_cancel (le_trans (by decide) bigx)
  have a : 333*P = 202*(x-1) := by linarith only [ep,xm]
  have b : 3300*Q = 2099*x+98800 := by linarith only [eq]
  have c : 111*R = 101*(x-1) := by linarith only [er,xm]
  have e : 9900*S = 2*(2099*x+98800) := by linarith only [es]
  have f : 1098900*(H+1) = 202*(2099*x+98800) := by linarith only [eh]
  have g : H+L+1 = x := by linarith only [eh,el]
  let N := L+x*H
  have idn : N = (H+1)*(x-1) := by
    dsimp [N]
    rw [← g, Nat.add_sub_cancel]
    ring
  have val : 1098900*N = 202*(x-1)*(2099*x+98800) := by
    rw [idn, ← mul_assoc, f]
    ring
  have eq1 : P*Q = N := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1098900)
    rw [val, ← a, ← b]
    ring
  have eq2 : S*R = N := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1098900)
    rw [val, show 1098900*(S*R) = 9900*S*(111*R) by ring, c, e]
    ring
  have big : x ≤ N := by
    have pos : 1 ≤ H := by linarith only [eh,bigx]
    exact le_trans (Nat.le_mul_of_pos_right x pos) (Nat.le_add_left _ _)
  exact ⟨big,val,eq1,eq2,by linarith only [ep,eq,bigx],
    by linarith only [es,er,bigx],by intro h; linarith only [ep,es,bigx,h]⟩

private theorem finalStep (d k x P Q R S H L : ℕ) (ex : x = 10^d) (hd : 1 ≤ d)
    (hx : k < x) (hp : IsDPal d P) (hq : IsDPal d Q) (hr : IsDPal d R)
    (hs : IsDPal d S) (hh : IsDPal d H) (hl : IsDPal d L)
    (big : x ≤ L+x*H) (val : 1098900*(L+x*H) = 202*(x-1)*(2099*x+98800))
    (eq1 : P*Q = L+x*H) (eq2 : S*R = L+x*H) (le1 : P ≤ Q) (le2 : S ≤ R) (ne : P ≠ S) :
    ∃ N : ℕ, k < N ∧ 1098900*N = 202*(x-1)*(2099*x+98800) ∧
      IsConcat d N ∧ 2 ≤ (decomps d N).card := by
  subst x
  refine ⟨L+10^d*H,lt_of_lt_of_le hx big,val,concat hd hh hl,Finset.one_lt_card.mpr
    ⟨(P,Q),member hd hp hq le1 eq1,(S,R),member hd hs hr le2 eq2,?_⟩⟩
  exact fun h => ne (congrArg Prod.fst h)

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a355148_R1.H1 := by
  intro k
  let d := 6*k+9
  let x : ℕ := 10^d
  have hd : 1 ≤ d := by unfold d; omega
  have hx : k < x := by
    exact lt_of_lt_of_le Nat.lt_two_pow_self
      (le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 10) k)
        (Nat.pow_le_pow_right (by decide) (by unfold d; omega : k ≤ d)))
  obtain ⟨P,hp,ep⟩ := block 6 0 6 6 0 0 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Q,hq,eq⟩ := block 6 3 6 0 6 0 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨R,hr,er⟩ := block 9 0 9 9 0 0 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S,hs,es⟩ := block 4 2 4 0 4 0 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨H,hh,eh⟩ := block 3 8 5 8 3 6 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨L,hl,el⟩ := block 6 1 4 1 6 3 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have bigx : 10^3 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 10)
    (le_trans (by decide : 3 ≤ 9) (Nat.le_add_left _ _))
  obtain ⟨big,val,eq1,eq2,le1,le2,ne⟩ := arith x P Q R S H L bigx ep eq er es eh el
  exact finalStep d k x P Q R S H L rfl hd hx hp hq hr hs hh hl big val eq1 eq2 le1 le2 ne
