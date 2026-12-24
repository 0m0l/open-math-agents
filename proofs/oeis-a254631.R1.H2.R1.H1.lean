import OMAReductions.R_oeis_a254631_R1_H2_R1

-- Credit: @Cameron-Lyons
/-!
Zhi-Wei Sun's A254631, the finite window in @Genovia35's reduction.

Keep two bitsets. The first records sums attained at least once, the
second sums attained at least twice. When we add the terms with a new
coordinate k, overlap with a previous sum certifies two distinct triples
because all previous coordinates were strictly less than k. Repetitions
already attained within a single slice are preserved as well.
-/

namespace TwoSums

def extend (A : ℕ × ℕ) (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | k+1 =>
    let b := extend A f k
    let more := A.1 <<< f k
    (b.1 ||| more, b.2 ||| (A.2 <<< f k) ||| (b.1 &&& more))

variable {α : Type}

def Sound (A : ℕ × ℕ) (P : ℕ → α → Prop) : Prop :=
  ∀ n, (A.1.testBit n = true → ∃ w, P n w) ∧
    (A.2.testBit n = true → ∃ w v, P n w ∧ P n v ∧ w ≠ v)

def More (P : ℕ → α → Prop) (f : ℕ → ℕ) (k n : ℕ) (w : ℕ × α) : Prop :=
  w.1 < k ∧ ∃ m, n = f w.1 + m ∧ P m w.2

lemma extend_sound {A : ℕ × ℕ} {P : ℕ → α → Prop} (h : Sound A P)
    (f : ℕ → ℕ) (k : ℕ) : Sound (extend A f k) (More P f k) := by
  induction k with
  | zero => intro n; simp [extend]
  | succ k ih =>
    intro n
    have old {w : ℕ × α} (hw : More P f k n w) : More P f (k+1) n w :=
      ⟨Nat.lt_succ_of_lt hw.1, hw.2⟩
    have new {w : α} (hl : f k ≤ n) (hw : P (n-f k) w) :
        More P f (k+1) n (k,w) :=
      ⟨Nat.lt_succ_self _, _, (Nat.add_sub_of_le hl).symm, hw⟩
    simp only [extend, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (ho|⟨hl,hx⟩)
      · obtain ⟨w,hw⟩ := (ih n).1 ho
        exact ⟨w,old hw⟩
      · obtain ⟨w,hw⟩ := (h _).1 hx
        exact ⟨_,new hl hw⟩
    · rintro ((ho|⟨hl,hx⟩)|⟨ho,hl,hx⟩)
      · obtain ⟨w,v,hw,hv,hd⟩ := (ih n).2 ho
        exact ⟨w,v,old hw,old hv,hd⟩
      · obtain ⟨w,v,hw,hv,hd⟩ := (h _).2 hx
        exact ⟨_,_,new hl hw,new hl hv,fun e => hd (congrArg Prod.snd e)⟩
      · obtain ⟨w,hw⟩ := (ih n).1 ho
        obtain ⟨v,hv⟩ := (h _).1 hx
        exact ⟨_,_,old hw,new hl hv,fun e => hw.1.ne (congrArg Prod.fst e)⟩

def tri (x : ℕ) := x * (x+1) / 2
def plus (y : ℕ) := y * (3*y+2)
def minus (z : ℕ) := z * (3*z-2)

def table (u v : ℕ) :=
  extend (extend (extend (1,0) minus v) plus v) tri u

def Eqn (n : ℕ) (t : ℕ × ℕ × ℕ) :=
  tri t.1 + plus t.2.1 + minus t.2.2 = n

private lemma trivial_sound : Sound (1,0) (fun n (_ : Unit) => n = 0) := by
  intro n
  simp [Nat.testBit_one_eq_true_iff_self_eq_zero]

private lemma twice (u v n : ℕ) (h : (table u v).2.testBit n = true) :
    ∃ a b, Eqn n a ∧ Eqn n b ∧ a ≠ b := by
  have cert := extend_sound (extend_sound (extend_sound trivial_sound minus v) plus v) tri u
  obtain ⟨⟨x,y,z,⟨⟩⟩,⟨x',y',z',⟨⟩⟩,ha,hb,hd⟩ := (cert n).2 h
  refine ⟨(x,y,z),(x',y',z'),?_,?_,?_⟩
  · rcases ha with ⟨_,m,hm,_,s,hs,_,r,hr,hz⟩
    change r = 0 at hz
    change n = tri x + m at hm
    change m = plus y + s at hs
    change s = minus z + r at hr
    change tri x + plus y + minus z = n
    omega
  · rcases hb with ⟨_,m,hm,_,s,hs,_,r,hr,hz⟩
    change r = 0 at hz
    change n = tri x' + m at hm
    change m = plus y' + s at hs
    change s = minus z' + r at hr
    change tri x' + plus y' + minus z' = n
    omega
  · exact fun e => hd (congrArg (fun t : ℕ × ℕ × ℕ => (t.1,t.2.1,t.2.2,())) e)

private lemma bounds {n : ℕ} {a : ℕ × ℕ × ℕ} (h : Eqn n a) :
    a ∈ Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1) := by
  obtain ⟨x,y,z⟩ := a
  change tri x + plus y + minus z = n at h
  have hx : x ≤ tri x := by
    unfold tri
    have : 2*x ≤ x*(x+1) := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x]
    omega
  have hy : y ≤ plus y := Nat.le_mul_of_pos_right _ (by omega)
  have hz : z ≤ minus z := by
    by_cases h0 : z = 0
    · omega
    · exact Nat.le_mul_of_pos_right _ (by omega)
  simp only [Finset.mem_product, Finset.mem_range]
  omega

private lemma count {u v n : ℕ} (h : (table u v).2.testBit n = true) :
    1 < OMA.S_oeis_a254631.a n := by
  obtain ⟨a,b,ha,hb,hd⟩ := twice u v n h
  exact Finset.one_lt_card.mpr
    ⟨a, Finset.mem_filter.mpr ⟨bounds ha,ha⟩, b, Finset.mem_filter.mpr ⟨bounds hb,hb⟩, hd⟩

private lemma interval {u v t n : ℕ}
    (check : (((table u v).2 >>> 36) &&& (2^t - 1)) = 2^t - 1)
    (lo : 36 ≤ n) (hi : n < 36 + t) : 1 < OMA.S_oeis_a254631.a n := by
  have h := congrArg (fun a : ℕ => a.testBit (n-36)) check
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.add_sub_of_le lo, decide_eq_true (by omega : n-36 < t), Bool.and_true] at h
  exact count h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem finite_range (n : ℕ) (lo : 35 < n) (hi : n ≤ 2000000) :
    1 < OMA.S_oeis_a254631.a n :=
  interval (u := 2001) (v := 220) (t := 1999965) (by decide +kernel) lo (by omega)

end TwoSums

theorem OMA.solution : OMA.R_oeis_a254631_R1_H2_R1.H1 := by
  intro n h h'
  exact TwoSums.finite_range n h (by omega)
