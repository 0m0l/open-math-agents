import OMAStatements.S_mo_165093

/-!
A counterexample to Dömötör Pálvölgyi's even-splitting conjecture in the
Rényi–Ulam game. Sudharsan Rajendiran formalized the question. The positive
certificate is a decision tree with repeated states shared. The loss proof
uses Berlekamp's transcript weights and a second-question congruence.

The search drew on Douglas Zare's small cases, the capacity searches of dtcrb
and KoaOkano, UlteriorAI's truthful-candidate filling lemma, and ordinarybob's
two-lie congruence examples. Bepolabs checked smaller cases and i-kacba proposed
searching near the transcript bound at larger lie budgets. The three-lie example,
strategy certificate and Lean refutation were produced for bdolan02.
-/

namespace EvenSplitRefutation
open OMA.S_mo_165093

private structure Pos where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

private def vec (s : Pos) : Fin 4 → ℕ := ![s.a, s.b, s.c, s.d]
private def unpack (f : Fin 4 → ℕ) : Pos := ⟨f 0, f 1, f 2, f 3⟩
private def mass (s : Pos) := s.a+s.b+s.c+s.d
private def legal (s q : Pos) : Prop :=
  q.a ≤ s.a ∧ q.b ≤ s.b ∧ q.c ≤ s.c ∧ q.d ≤ s.d

private instance (s q : Pos) : Decidable (legal s q) := by unfold legal; infer_instance

private def yes (s q : Pos) : Pos :=
  ⟨q.a, q.b+(s.a-q.a), q.c+(s.b-q.b), q.d+(s.c-q.c)⟩
private def no (s q : Pos) : Pos :=
  ⟨s.a-q.a, (s.b-q.b)+q.a, (s.c-q.c)+q.b, (s.d-q.d)+q.c⟩
private def won (k : ℕ) (s : Pos) : Prop := @Win 3 k (vec s)

private theorem vec_unpack (f : Fin 4 → ℕ) : vec (unpack f) = f := by
  funext i; fin_cases i <;> rfl

private theorem yes_vec (s q : Pos) : yesState (vec s) (vec q) = vec (yes s q) := by
  funext i; fin_cases i <;> rfl

private theorem no_vec (s q : Pos) : noState (vec s) (vec q) = vec (no s q) := by
  funext i; fin_cases i <;> rfl

private theorem mass_vec (s : Pos) : ∑ i, vec s i = mass s := by
  simp [vec,mass,Fin.sum_univ_succ,Nat.add_assoc]

private theorem legal_vec {s q : Pos} : vec q ≤ vec s ↔ legal s q := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨ha,hb,hc,hd⟩ i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd

private theorem terminal (k : ℕ) (s : Pos) (h : mass s ≤ 1) : won k s := by
  have hm : ∑ i, vec s i ≤ 1 := by rwa [mass_vec]
  cases k with
  | zero => exact hm
  | succ k => exact Or.inl hm

private theorem step {k : ℕ} (s q : Pos) (hq : legal s q)
    (hy : won k (yes s q)) (hn : won k (no s q)) : won (k+1) s := by
  refine Or.inr ⟨vec q, legal_vec.mpr hq, ?_, ?_⟩
  · rw [yes_vec]; exact hy
  · rw [no_vec]; exact hn

private theorem split_win {k : ℕ} {s : Pos} (h : won (k+1) s) :
    ∃ q, legal s q ∧ won k (yes s q) ∧ won k (no s q) := by
  rcases h with h | ⟨f,hf,hy,hn⟩
  · rw [mass_vec] at h
    refine ⟨⟨0,0,0,0⟩,by simp [legal],terminal k _ ?_,terminal k _ ?_⟩ <;>
      simp [yes,no,mass] at * <;> omega
  · refine ⟨unpack f,legal_vec.mp (by simpa only [vec_unpack] using hf),?_,?_⟩
    · change Win k (vec (yes s (unpack f)))
      rw [← yes_vec,vec_unpack]; exact hy
    · change Win k (vec (no s (unpack f)))
      rw [← no_vec,vec_unpack]; exact hn

private def weights : ℕ → Pos
  | 0 => ⟨1,1,1,1⟩
  | k+1 => let w := weights k; ⟨w.a+w.b,w.b+w.c,w.c+w.d,w.d⟩

private def volume (k : ℕ) (s : Pos) : ℕ :=
  let w := weights k
  w.a*s.a+w.b*s.b+w.c*s.c+w.d*s.d

private theorem conserve (k : ℕ) (s q : Pos) (hq : legal s q) :
    volume (k+1) s = volume k (yes s q) + volume k (no s q) := by
  rcases s with ⟨a,b,c,d⟩
  rcases q with ⟨i,j,l,m⟩
  obtain ⟨ha,hb,hc,hd⟩ := hq
  dsimp at ha hb hc hd
  obtain ⟨a',rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b',rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c',rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨d',rfl⟩ := Nat.exists_eq_add_of_le hd
  simp [volume,weights,yes,no]
  ring

private theorem sphere {k : ℕ} {s : Pos} (h : won k s) : volume k s ≤ 2^k := by
  induction k generalizing s with
  | zero =>
    change ∑ i, vec s i ≤ 1 at h
    rw [mass_vec] at h
    simpa [volume,weights,mass] using h
  | succ k ih =>
    obtain ⟨q,hq,hy,hn⟩ := split_win h
    rw [conserve k s q hq,pow_succ]
    simpa only [Nat.mul_two] using Nat.add_le_add (ih hy) (ih hn)

private theorem bound19 {s : Pos} (h : won 19 s) :
    1160*s.a+191*s.b+20*s.c+s.d ≤ 524288 := by
  have hw : weights 19 = ⟨1160,191,20,1⟩ := by decide
  have h' := sphere h
  simpa [volume,hw] using h'

private theorem bound20 {s : Pos} (h : won 20 s) :
    1351*s.a+211*s.b+21*s.c+s.d ≤ 1048576 := by
  have hw : weights 20 = ⟨1351,211,21,1⟩ := by decide
  have h' := sphere h
  simpa [volume,hw] using h'

private theorem arithmetic_parity (a b c d i j l m : Nat)
    (ha : i ≤ a) (hb : j ≤ b) (hc : l ≤ c) (hd : m ≤ d)
    (y : 1160*i+191*(j+(a-i))+20*(l+(b-j))+(m+(c-l)) ≤ 524288)
    (n : 1160*(a-i)+191*((b-j)+i)+20*((c-l)+j)+((d-m)+l) ≤ 524288) :
    (a+b+c) % 2 = 0 ∨ 1351*a+211*b+21*c+19 ≤ 1048576 := by
  by_cases hp : (a+b+c) % 2 = 0
  · exact Or.inl hp
  right
  have hodd : (51*a+9*b+c) % 2 = 1 := by omega
  have ne : 2*(51*i+9*j+l) ≠ 51*a+9*b+c := by omega
  by_cases hlo : 2*(51*i+9*j+l)<51*a+9*b+c <;> omega

private theorem arithmetic_balanced (a b c d : Nat)
    (ha : a ≤ 1168) (hb : b ≤ 1173) (hc : c ≤ 26) (hd : d ≤ 21)
    (vy : 1351*a+211*(b+(1168-a))+21*(c+(1173-b))+(d+(26-c)) ≤ 1048576)
    (vn : 1351*(1168-a)+211*((1173-b)+a)+21*((26-c)+b)+((21-d)+c) ≤ 1048576)
    (py : (a+(b+(1168-a))+(c+(1173-b)))%2=0 ∨
      1351*a+211*(b+(1168-a))+21*(c+(1173-b))+19 ≤ 1048576)
    (pn : ((1168-a)+((1173-b)+a)+((26-c)+b))%2=0 ∨
      1351*(1168-a)+211*((1173-b)+a)+21*((26-c)+b)+19 ≤ 1048576) : False := by
  let u := 6*a+b
  have strip : 77745 ≤ 19*u+2*c ∧ 19*u+2*c ≤ 77746 := by dsimp [u]; omega
  have hu : u=4090 ∨ u=4091 := by omega
  rcases hu with hu | hu
  · have hc' : c=18 := by dsimp [u] at hu; omega
    dsimp [u] at hu
    rcases py with he | hw <;> omega
  · have hc' : c=8 := by dsimp [u] at hu; omega
    dsimp [u] at hu
    rcases pn with he | hw <;> omega

/-- An odd number of candidates with lies remaining costs 19 transcripts
when the next question is asked with 20 questions left. -/
private theorem parity20 {s : Pos} (h : won 20 s) :
    (s.a+s.b+s.c) % 2 = 0 ∨ 1351*s.a+211*s.b+21*s.c+19 ≤ 1048576 := by
  obtain ⟨q, ⟨ha,hb,hc,hd⟩, hy, hn⟩ := split_win h
  exact arithmetic_parity s.a s.b s.c s.d q.a q.b q.c q.d ha hb hc hd (bound19 hy) (bound19 hn)

private theorem balanced_loses : ¬ won 21 ⟨1168,1173,26,21⟩ := by
  intro h
  obtain ⟨q, ⟨ha,hb,hc,hd⟩, hy, hn⟩ := split_win h
  exact arithmetic_balanced q.a q.b q.c q.d ha hb hc hd (bound20 hy) (bound20 hn) (parity20 hy) (parity20 hn)


/- Winning continuations in topological order. Each internal row supplies
a legal question and the two previously proved answer states. -/
private theorem w0 : won 1 ⟨0, 0, 0, 1⟩ :=
  terminal 1 ⟨0, 0, 0, 1⟩ (by decide)

private theorem w1 : won 0 ⟨0, 0, 0, 1⟩ :=
  terminal 0 ⟨0, 0, 0, 1⟩ (by decide)

private theorem w2 : won 1 ⟨0, 0, 0, 2⟩ :=
  step ⟨0, 0, 0, 2⟩ ⟨0, 0, 0, 1⟩ (by decide) w1 w1

private theorem w3 : won 2 ⟨0, 0, 0, 3⟩ :=
  step ⟨0, 0, 0, 3⟩ ⟨0, 0, 0, 1⟩ (by decide) w0 w2

private theorem w4 : won 2 ⟨0, 0, 0, 4⟩ :=
  step ⟨0, 0, 0, 4⟩ ⟨0, 0, 0, 2⟩ (by decide) w2 w2

private theorem w5 : won 3 ⟨0, 0, 0, 7⟩ :=
  step ⟨0, 0, 0, 7⟩ ⟨0, 0, 0, 3⟩ (by decide) w3 w4

private theorem w6 : won 3 ⟨0, 0, 0, 8⟩ :=
  step ⟨0, 0, 0, 8⟩ ⟨0, 0, 0, 4⟩ (by decide) w4 w4

private theorem w7 : won 4 ⟨0, 0, 0, 15⟩ :=
  step ⟨0, 0, 0, 15⟩ ⟨0, 0, 0, 7⟩ (by decide) w5 w6

private theorem w8 : won 1 ⟨0, 0, 1, 0⟩ :=
  terminal 1 ⟨0, 0, 1, 0⟩ (by decide)

private theorem w9 : won 2 ⟨0, 0, 1, 1⟩ :=
  step ⟨0, 0, 1, 1⟩ ⟨0, 0, 0, 1⟩ (by decide) w2 w8

private theorem w10 : won 3 ⟨0, 0, 1, 4⟩ :=
  step ⟨0, 0, 1, 4⟩ ⟨0, 0, 0, 3⟩ (by decide) w4 w9

private theorem w11 : won 4 ⟨0, 0, 1, 11⟩ :=
  step ⟨0, 0, 1, 11⟩ ⟨0, 0, 0, 7⟩ (by decide) w6 w10

private theorem w12 : won 5 ⟨0, 0, 1, 25⟩ :=
  step ⟨0, 0, 1, 25⟩ ⟨0, 0, 0, 14⟩ (by decide) w7 w11

private theorem w13 : won 5 ⟨0, 0, 2, 20⟩ :=
  step ⟨0, 0, 2, 20⟩ ⟨0, 0, 1, 10⟩ (by decide) w11 w11

private theorem w14 : won 6 ⟨0, 0, 3, 42⟩ :=
  step ⟨0, 0, 3, 42⟩ ⟨0, 0, 1, 23⟩ (by decide) w12 w13

private theorem w15 : won 6 ⟨0, 0, 4, 36⟩ :=
  step ⟨0, 0, 4, 36⟩ ⟨0, 0, 2, 18⟩ (by decide) w13 w13

private theorem w16 : won 7 ⟨0, 0, 7, 71⟩ :=
  step ⟨0, 0, 7, 71⟩ ⟨0, 0, 3, 38⟩ (by decide) w14 w15

private theorem w17 : won 4 ⟨0, 0, 2, 6⟩ :=
  step ⟨0, 0, 2, 6⟩ ⟨0, 0, 1, 3⟩ (by decide) w10 w10

private theorem w18 : won 5 ⟨0, 0, 4, 8⟩ :=
  step ⟨0, 0, 4, 8⟩ ⟨0, 0, 2, 4⟩ (by decide) w17 w17

private theorem w19 : won 3 ⟨0, 0, 2, 0⟩ :=
  step ⟨0, 0, 2, 0⟩ ⟨0, 0, 1, 0⟩ (by decide) w9 w9

private theorem w20 : won 2 ⟨0, 1, 0, 0⟩ :=
  terminal 2 ⟨0, 1, 0, 0⟩ (by decide)

private theorem w21 : won 3 ⟨0, 1, 0, 1⟩ :=
  step ⟨0, 1, 0, 1⟩ ⟨0, 0, 0, 1⟩ (by decide) w9 w20

private theorem w22 : won 4 ⟨0, 1, 1, 0⟩ :=
  step ⟨0, 1, 1, 0⟩ ⟨0, 0, 1, 0⟩ (by decide) w19 w21

private theorem w23 : won 5 ⟨0, 1, 1, 10⟩ :=
  step ⟨0, 1, 1, 10⟩ ⟨0, 0, 0, 10⟩ (by decide) w11 w22

private theorem w24 : won 6 ⟨0, 1, 4, 14⟩ :=
  step ⟨0, 1, 4, 14⟩ ⟨0, 0, 3, 7⟩ (by decide) w18 w23

private theorem w25 : won 7 ⟨0, 1, 7, 43⟩ :=
  step ⟨0, 1, 7, 43⟩ ⟨0, 0, 3, 32⟩ (by decide) w15 w24

private theorem w26 : won 8 ⟨0, 1, 13, 101⟩ :=
  step ⟨0, 1, 13, 101⟩ ⟨0, 0, 6, 64⟩ (by decide) w16 w25

private theorem w27 : won 8 ⟨0, 2, 12, 74⟩ :=
  step ⟨0, 2, 12, 74⟩ ⟨0, 1, 6, 37⟩ (by decide) w25 w25

private theorem w28 : won 9 ⟨0, 3, 22, 153⟩ :=
  step ⟨0, 3, 22, 153⟩ ⟨0, 1, 11, 90⟩ (by decide) w26 w27

private theorem w29 : won 5 ⟨0, 0, 3, 14⟩ :=
  step ⟨0, 0, 3, 14⟩ ⟨0, 0, 1, 9⟩ (by decide) w11 w17

private theorem w30 : won 6 ⟨0, 0, 5, 29⟩ :=
  step ⟨0, 0, 5, 29⟩ ⟨0, 0, 2, 17⟩ (by decide) w13 w29

private theorem w31 : won 7 ⟨0, 1, 8, 35⟩ :=
  step ⟨0, 1, 8, 35⟩ ⟨0, 0, 4, 25⟩ (by decide) w30 w24

private theorem w32 : won 8 ⟨0, 2, 13, 65⟩ :=
  step ⟨0, 2, 13, 65⟩ ⟨0, 1, 6, 36⟩ (by decide) w25 w31

private theorem w33 : won 9 ⟨0, 4, 22, 108⟩ :=
  step ⟨0, 4, 22, 108⟩ ⟨0, 2, 11, 54⟩ (by decide) w32 w32

private theorem w34 : won 10 ⟨0, 7, 37, 224⟩ :=
  step ⟨0, 7, 37, 224⟩ ⟨0, 3, 18, 134⟩ (by decide) w28 w33

private theorem w35 : won 6 ⟨0, 0, 8, 8⟩ :=
  step ⟨0, 0, 8, 8⟩ ⟨0, 0, 4, 4⟩ (by decide) w18 w18

private theorem w36 : won 7 ⟨0, 1, 11, 11⟩ :=
  step ⟨0, 1, 11, 11⟩ ⟨0, 0, 7, 4⟩ (by decide) w35 w24

private theorem w37 : won 7 ⟨0, 2, 6, 22⟩ :=
  step ⟨0, 2, 6, 22⟩ ⟨0, 1, 3, 11⟩ (by decide) w24 w24

private theorem w38 : won 8 ⟨0, 3, 14, 19⟩ :=
  step ⟨0, 3, 14, 19⟩ ⟨0, 1, 9, 6⟩ (by decide) w36 w37

private theorem w39 : won 4 ⟨0, 0, 0, 16⟩ :=
  step ⟨0, 0, 0, 16⟩ ⟨0, 0, 0, 8⟩ (by decide) w6 w6

private theorem w40 : won 5 ⟨0, 0, 1, 26⟩ :=
  step ⟨0, 0, 1, 26⟩ ⟨0, 0, 0, 15⟩ (by decide) w39 w11

private theorem w41 : won 6 ⟨0, 1, 1, 35⟩ :=
  step ⟨0, 1, 1, 35⟩ ⟨0, 0, 0, 25⟩ (by decide) w40 w23

private theorem w42 : won 5 ⟨0, 2, 0, 0⟩ :=
  step ⟨0, 2, 0, 0⟩ ⟨0, 1, 0, 0⟩ (by decide) w22 w22

private theorem w43 : won 3 ⟨1, 0, 0, 0⟩ :=
  terminal 3 ⟨1, 0, 0, 0⟩ (by decide)

private theorem w44 : won 4 ⟨1, 0, 0, 1⟩ :=
  step ⟨1, 0, 0, 1⟩ ⟨0, 0, 0, 1⟩ (by decide) w21 w43

private theorem w45 : won 5 ⟨1, 0, 1, 0⟩ :=
  step ⟨1, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ (by decide) w22 w44

private theorem w46 : won 6 ⟨1, 1, 0, 0⟩ :=
  step ⟨1, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩ (by decide) w42 w45

private theorem w47 : won 7 ⟨1, 1, 0, 35⟩ :=
  step ⟨1, 1, 0, 35⟩ ⟨0, 0, 0, 35⟩ (by decide) w41 w46

private theorem w48 : won 8 ⟨1, 1, 10, 36⟩ :=
  step ⟨1, 1, 10, 36⟩ ⟨0, 0, 10, 11⟩ (by decide) w36 w47

private theorem w49 : won 9 ⟨1, 3, 21, 34⟩ :=
  step ⟨1, 3, 21, 34⟩ ⟨0, 2, 13, 11⟩ (by decide) w38 w48

private theorem w50 : won 10 ⟨1, 6, 37, 105⟩ :=
  step ⟨1, 6, 37, 105⟩ ⟨0, 3, 19, 90⟩ (by decide) w33 w49

private theorem w51 : won 11 ⟨1, 12, 62, 267⟩ :=
  step ⟨1, 12, 62, 267⟩ ⟨0, 6, 31, 193⟩ (by decide) w34 w50

private theorem w52 : won 6 ⟨0, 0, 3, 43⟩ :=
  step ⟨0, 0, 3, 43⟩ ⟨0, 0, 1, 24⟩ (by decide) w40 w13

private theorem w53 : won 7 ⟨0, 0, 7, 72⟩ :=
  step ⟨0, 0, 7, 72⟩ ⟨0, 0, 3, 39⟩ (by decide) w52 w15

private theorem w54 : won 8 ⟨0, 1, 13, 102⟩ :=
  step ⟨0, 1, 13, 102⟩ ⟨0, 0, 6, 65⟩ (by decide) w53 w25

private theorem w55 : won 9 ⟨0, 3, 22, 154⟩ :=
  step ⟨0, 3, 22, 154⟩ ⟨0, 1, 11, 91⟩ (by decide) w54 w27

private theorem w56 : won 10 ⟨0, 7, 37, 225⟩ :=
  step ⟨0, 7, 37, 225⟩ ⟨0, 3, 18, 135⟩ (by decide) w55 w33

private theorem w57 : won 8 ⟨0, 2, 14, 56⟩ :=
  step ⟨0, 2, 14, 56⟩ ⟨0, 1, 7, 28⟩ (by decide) w31 w31

private theorem w58 : won 9 ⟨0, 4, 23, 98⟩ :=
  step ⟨0, 4, 23, 98⟩ ⟨0, 2, 11, 53⟩ (by decide) w32 w57

private theorem w59 : won 10 ⟨1, 6, 38, 94⟩ :=
  step ⟨1, 6, 38, 94⟩ ⟨0, 3, 20, 80⟩ (by decide) w58 w49

private theorem w60 : won 11 ⟨1, 12, 63, 256⟩ :=
  step ⟨1, 12, 63, 256⟩ ⟨0, 6, 31, 193⟩ (by decide) w56 w59

private theorem w61 : won 12 ⟨2, 22, 103, 420⟩ :=
  step ⟨2, 22, 103, 420⟩ ⟨1, 11, 51, 215⟩ (by decide) w51 w60

private theorem w62 : won 9 ⟨0, 3, 23, 144⟩ :=
  step ⟨0, 3, 23, 144⟩ ⟨0, 1, 11, 90⟩ (by decide) w54 w32

private theorem w63 : won 10 ⟨0, 7, 38, 214⟩ :=
  step ⟨0, 7, 38, 214⟩ ⟨0, 3, 19, 125⟩ (by decide) w62 w33

private theorem w64 : won 6 ⟨0, 0, 6, 22⟩ :=
  step ⟨0, 0, 6, 22⟩ ⟨0, 0, 3, 11⟩ (by decide) w29 w29

private theorem w65 : won 7 ⟨0, 1, 9, 27⟩ :=
  step ⟨0, 1, 9, 27⟩ ⟨0, 0, 5, 18⟩ (by decide) w64 w24

private theorem w66 : won 6 ⟨0, 0, 7, 15⟩ :=
  step ⟨0, 0, 7, 15⟩ ⟨0, 0, 3, 10⟩ (by decide) w29 w18

private theorem w67 : won 7 ⟨0, 1, 10, 19⟩ :=
  step ⟨0, 1, 10, 19⟩ ⟨0, 0, 6, 11⟩ (by decide) w66 w24

private theorem w68 : won 8 ⟨0, 2, 17, 29⟩ :=
  step ⟨0, 2, 17, 29⟩ ⟨0, 1, 8, 18⟩ (by decide) w65 w67

private theorem w69 : won 9 ⟨0, 4, 30, 28⟩ :=
  step ⟨0, 4, 30, 28⟩ ⟨0, 2, 15, 14⟩ (by decide) w68 w68

private theorem w70 : won 8 ⟨0, 4, 8, 36⟩ :=
  step ⟨0, 4, 8, 36⟩ ⟨0, 2, 4, 18⟩ (by decide) w37 w37

private theorem w71 : won 9 ⟨1, 4, 14, 58⟩ :=
  step ⟨1, 4, 14, 58⟩ ⟨0, 3, 7, 29⟩ (by decide) w70 w48

private theorem w72 : won 10 ⟨1, 7, 37, 49⟩ :=
  step ⟨1, 7, 37, 49⟩ ⟨0, 3, 26, 17⟩ (by decide) w69 w71

private theorem w73 : won 11 ⟨1, 13, 62, 201⟩ :=
  step ⟨1, 13, 62, 201⟩ ⟨0, 6, 31, 183⟩ (by decide) w63 w72

private theorem w74 : won 12 ⟨2, 23, 102, 355⟩ :=
  step ⟨2, 23, 102, 355⟩ ⟨1, 11, 51, 205⟩ (by decide) w60 w73

private theorem w75 : won 13 ⟨4, 41, 164, 611⟩ :=
  step ⟨4, 41, 164, 611⟩ ⟨2, 20, 82, 338⟩ (by decide) w61 w74

private theorem w76 : won 10 ⟨0, 7, 39, 203⟩ :=
  step ⟨0, 7, 39, 203⟩ ⟨0, 3, 19, 124⟩ (by decide) w62 w58

private theorem w77 : won 8 ⟨0, 2, 18, 20⟩ :=
  step ⟨0, 2, 18, 20⟩ ⟨0, 1, 9, 10⟩ (by decide) w67 w67

private theorem w78 : won 9 ⟨0, 4, 31, 18⟩ :=
  step ⟨0, 4, 31, 18⟩ ⟨0, 2, 15, 13⟩ (by decide) w68 w77

private theorem w79 : won 10 ⟨1, 7, 38, 38⟩ :=
  step ⟨1, 7, 38, 38⟩ ⟨0, 3, 27, 7⟩ (by decide) w78 w71

private theorem w80 : won 11 ⟨1, 13, 64, 177⟩ :=
  step ⟨1, 13, 64, 177⟩ ⟨0, 6, 32, 171⟩ (by decide) w76 w79

private theorem w81 : won 8 ⟨0, 2, 16, 38⟩ :=
  step ⟨0, 2, 16, 38⟩ ⟨0, 1, 8, 19⟩ (by decide) w65 w65

private theorem w82 : won 9 ⟨0, 4, 29, 38⟩ :=
  step ⟨0, 4, 29, 38⟩ ⟨0, 2, 14, 23⟩ (by decide) w81 w68

private theorem w83 : won 10 ⟨1, 7, 36, 60⟩ :=
  step ⟨1, 7, 36, 60⟩ ⟨0, 3, 25, 27⟩ (by decide) w82 w71

private theorem w84 : won 11 ⟨2, 12, 60, 60⟩ :=
  step ⟨2, 12, 60, 60⟩ ⟨1, 6, 30, 30⟩ (by decide) w83 w83

private theorem w85 : won 12 ⟨3, 22, 102, 135⟩ :=
  step ⟨3, 22, 102, 135⟩ ⟨1, 11, 53, 128⟩ (by decide) w80 w84

private theorem w86 : won 13 ⟨5, 40, 164, 326⟩ :=
  step ⟨5, 40, 164, 326⟩ ⟨2, 20, 82, 273⟩ (by decide) w74 w85

private theorem w87 : won 14 ⟨9, 72, 256, 681⟩ :=
  step ⟨9, 72, 256, 681⟩ ⟨4, 36, 128, 483⟩ (by decide) w75 w86

private theorem w88 : won 11 ⟨1, 12, 62, 268⟩ :=
  step ⟨1, 12, 62, 268⟩ ⟨0, 6, 31, 194⟩ (by decide) w56 w50

private theorem w89 : won 12 ⟨2, 22, 103, 421⟩ :=
  step ⟨2, 22, 103, 421⟩ ⟨1, 11, 51, 216⟩ (by decide) w88 w60

private theorem w90 : won 11 ⟨1, 13, 63, 189⟩ :=
  step ⟨1, 13, 63, 189⟩ ⟨0, 6, 31, 182⟩ (by decide) w63 w79

private theorem w91 : won 12 ⟨2, 23, 103, 342⟩ :=
  step ⟨2, 23, 103, 342⟩ ⟨1, 11, 51, 204⟩ (by decide) w60 w90

private theorem w92 : won 13 ⟨4, 41, 165, 598⟩ :=
  step ⟨4, 41, 165, 598⟩ ⟨2, 20, 82, 338⟩ (by decide) w89 w91

private theorem w93 : won 9 ⟨0, 4, 24, 88⟩ :=
  step ⟨0, 4, 24, 88⟩ ⟨0, 2, 12, 44⟩ (by decide) w57 w57

private theorem w94 : won 10 ⟨1, 6, 39, 83⟩ :=
  step ⟨1, 6, 39, 83⟩ ⟨0, 3, 21, 70⟩ (by decide) w93 w49

private theorem w95 : won 11 ⟨1, 12, 65, 232⟩ :=
  step ⟨1, 12, 65, 232⟩ ⟨0, 6, 32, 181⟩ (by decide) w63 w94

private theorem w96 : won 12 ⟨2, 23, 106, 303⟩ :=
  step ⟨2, 23, 106, 303⟩ ⟨1, 11, 53, 179⟩ (by decide) w95 w80

private theorem w97 : won 7 ⟨0, 0, 8, 64⟩ :=
  step ⟨0, 0, 8, 64⟩ ⟨0, 0, 4, 32⟩ (by decide) w15 w15

private theorem w98 : won 8 ⟨0, 1, 14, 93⟩ :=
  step ⟨0, 1, 14, 93⟩ ⟨0, 0, 7, 57⟩ (by decide) w97 w25

private theorem w99 : won 9 ⟨0, 3, 25, 124⟩ :=
  step ⟨0, 3, 25, 124⟩ ⟨0, 1, 12, 80⟩ (by decide) w98 w57

private theorem w100 : won 8 ⟨0, 2, 15, 47⟩ :=
  step ⟨0, 2, 15, 47⟩ ⟨0, 1, 7, 27⟩ (by decide) w31 w65

private theorem w101 : won 9 ⟨0, 4, 25, 78⟩ :=
  step ⟨0, 4, 25, 78⟩ ⟨0, 2, 12, 43⟩ (by decide) w57 w100

private theorem w102 : won 10 ⟨0, 7, 43, 159⟩ :=
  step ⟨0, 7, 43, 159⟩ ⟨0, 3, 21, 102⟩ (by decide) w99 w101

private theorem w103 : won 11 ⟨1, 13, 68, 129⟩ :=
  step ⟨1, 13, 68, 129⟩ ⟨0, 6, 36, 127⟩ (by decide) w102 w79

private theorem w104 : won 9 ⟨0, 4, 27, 58⟩ :=
  step ⟨0, 4, 27, 58⟩ ⟨0, 2, 13, 33⟩ (by decide) w100 w81

private theorem w105 : won 10 ⟨1, 7, 34, 82⟩ :=
  step ⟨1, 7, 34, 82⟩ ⟨0, 3, 23, 47⟩ (by decide) w104 w71

private theorem w106 : won 9 ⟨0, 5, 27, 12⟩ :=
  step ⟨0, 5, 27, 12⟩ ⟨0, 2, 15, 8⟩ (by decide) w77 w38

private theorem w107 : won 10 ⟨1, 8, 33, 37⟩ :=
  step ⟨1, 8, 33, 37⟩ ⟨0, 4, 23, 2⟩ (by decide) w106 w71

private theorem w108 : won 11 ⟨2, 13, 54, 65⟩ :=
  step ⟨2, 13, 54, 65⟩ ⟨1, 6, 27, 55⟩ (by decide) w105 w107

private theorem w109 : won 12 ⟨3, 23, 99, 95⟩ :=
  step ⟨3, 23, 99, 95⟩ ⟨1, 11, 56, 86⟩ (by decide) w103 w108

private theorem w110 : won 13 ⟨5, 41, 164, 234⟩ :=
  step ⟨5, 41, 164, 234⟩ ⟨2, 20, 85, 224⟩ (by decide) w96 w109

private theorem w111 : won 14 ⟨9, 73, 256, 576⟩ :=
  step ⟨9, 73, 256, 576⟩ ⟨4, 36, 128, 470⟩ (by decide) w92 w110

private theorem w112 : won 15 ⟨18, 127, 385, 872⟩ :=
  step ⟨18, 127, 385, 872⟩ ⟨9, 63, 192, 488⟩ (by decide) w87 w111

private theorem w113 : won 15 ⟨18, 128, 384, 768⟩ :=
  step ⟨18, 128, 384, 768⟩ ⟨9, 64, 192, 384⟩ (by decide) w111 w111

private theorem w114 : won 16 ⟨36, 219, 550, 1090⟩ :=
  step ⟨36, 219, 550, 1090⟩ ⟨18, 109, 275, 597⟩ (by decide) w112 w113

private theorem w115 : won 12 ⟨2, 22, 104, 408⟩ :=
  step ⟨2, 22, 104, 408⟩ ⟨1, 11, 52, 204⟩ (by decide) w60 w60

private theorem w116 : won 13 ⟨4, 41, 166, 584⟩ :=
  step ⟨4, 41, 166, 584⟩ ⟨2, 20, 83, 325⟩ (by decide) w115 w91

private theorem w117 : won 11 ⟨1, 12, 66, 220⟩ :=
  step ⟨1, 12, 66, 220⟩ ⟨0, 6, 33, 170⟩ (by decide) w76 w94

private theorem w118 : won 9 ⟨0, 3, 24, 134⟩ :=
  step ⟨0, 3, 24, 134⟩ ⟨0, 1, 12, 81⟩ (by decide) w98 w32

private theorem w119 : won 10 ⟨0, 7, 40, 192⟩ :=
  step ⟨0, 7, 40, 192⟩ ⟨0, 3, 20, 114⟩ (by decide) w118 w58

private theorem w120 : won 11 ⟨1, 13, 65, 165⟩ :=
  step ⟨1, 13, 65, 165⟩ ⟨0, 6, 33, 160⟩ (by decide) w119 w79

private theorem w121 : won 12 ⟨2, 23, 108, 277⟩ :=
  step ⟨2, 23, 108, 277⟩ ⟨1, 11, 54, 166⟩ (by decide) w117 w120

private theorem w122 : won 13 ⟨5, 41, 166, 206⟩ :=
  step ⟨5, 41, 166, 206⟩ ⟨2, 20, 87, 198⟩ (by decide) w121 w109

private theorem w123 : won 14 ⟨9, 73, 259, 531⟩ :=
  step ⟨9, 73, 259, 531⟩ ⟨4, 36, 129, 454⟩ (by decide) w116 w122

private theorem w124 : won 11 ⟨1, 12, 64, 244⟩ :=
  step ⟨1, 12, 64, 244⟩ ⟨0, 6, 32, 182⟩ (by decide) w63 w59

private theorem w125 : won 12 ⟨2, 23, 104, 329⟩ :=
  step ⟨2, 23, 104, 329⟩ ⟨1, 11, 52, 192⟩ (by decide) w124 w90

private theorem w126 : won 13 ⟨4, 41, 167, 570⟩ :=
  step ⟨4, 41, 167, 570⟩ ⟨2, 20, 83, 324⟩ (by decide) w115 w125

private theorem w127 : won 14 ⟨9, 73, 260, 516⟩ :=
  step ⟨9, 73, 260, 516⟩ ⟨4, 36, 130, 440⟩ (by decide) w126 w122

private theorem w128 : won 15 ⟨18, 128, 391, 656⟩ :=
  step ⟨18, 128, 391, 656⟩ ⟨9, 64, 195, 335⟩ (by decide) w123 w127

private theorem w129 : won 13 ⟨4, 42, 165, 506⟩ :=
  step ⟨4, 42, 165, 506⟩ ⟨2, 21, 82, 259⟩ (by decide) w91 w125

private theorem w130 : won 12 ⟨2, 23, 107, 290⟩ :=
  step ⟨2, 23, 107, 290⟩ ⟨1, 11, 53, 178⟩ (by decide) w95 w120

private theorem w131 : won 13 ⟨5, 41, 165, 220⟩ :=
  step ⟨5, 41, 165, 220⟩ ⟨2, 20, 86, 211⟩ (by decide) w130 w109

private theorem w132 : won 14 ⟨9, 74, 256, 470⟩ :=
  step ⟨9, 74, 256, 470⟩ ⟨4, 37, 128, 378⟩ (by decide) w129 w131

private theorem w133 : won 8 ⟨0, 1, 15, 84⟩ :=
  step ⟨0, 1, 15, 84⟩ ⟨0, 0, 7, 56⟩ (by decide) w97 w31

private theorem w134 : won 9 ⟨0, 3, 26, 114⟩ :=
  step ⟨0, 3, 26, 114⟩ ⟨0, 1, 13, 71⟩ (by decide) w133 w57

private theorem w135 : won 10 ⟨0, 7, 44, 148⟩ :=
  step ⟨0, 7, 44, 148⟩ ⟨0, 3, 22, 92⟩ (by decide) w134 w101

private theorem w136 : won 11 ⟨1, 13, 69, 117⟩ :=
  step ⟨1, 13, 69, 117⟩ ⟨0, 6, 37, 116⟩ (by decide) w135 w79

private theorem w137 : won 12 ⟨3, 23, 100, 82⟩ :=
  step ⟨3, 23, 100, 82⟩ ⟨1, 11, 57, 74⟩ (by decide) w136 w108

private theorem w138 : won 13 ⟨5, 41, 162, 262⟩ :=
  step ⟨5, 41, 162, 262⟩ ⟨2, 20, 82, 262⟩ (by decide) w91 w137

private theorem w139 : won 12 ⟨2, 24, 103, 263⟩ :=
  step ⟨2, 24, 103, 263⟩ ⟨1, 12, 51, 137⟩ (by decide) w90 w80

private theorem w140 : won 13 ⟨5, 42, 161, 184⟩ :=
  step ⟨5, 42, 161, 184⟩ ⟨2, 21, 82, 184⟩ (by decide) w139 w137

private theorem w141 : won 14 ⟨10, 73, 250, 196⟩ :=
  step ⟨10, 73, 250, 196⟩ ⟨5, 36, 125, 137⟩ (by decide) w138 w140

private theorem w142 : won 15 ⟨19, 128, 378, 288⟩ :=
  step ⟨19, 128, 378, 288⟩ ⟨9, 64, 192, 284⟩ (by decide) w132 w141

private theorem w143 : won 16 ⟨37, 219, 550, 394⟩ :=
  step ⟨37, 219, 550, 394⟩ ⟨18, 109, 281, 387⟩ (by decide) w128 w142

private theorem w144 : won 17 ⟨73, 365, 735, 749⟩ :=
  step ⟨73, 365, 735, 749⟩ ⟨36, 182, 367, 722⟩ (by decide) w114 w143

private theorem w145 : won 18 ⟨146, 584, 886, 612⟩ :=
  step ⟨146, 584, 886, 612⟩ ⟨73, 292, 443, 306⟩ (by decide) w144 w144

private theorem w146 : won 13 ⟨4, 41, 164, 612⟩ :=
  step ⟨4, 41, 164, 612⟩ ⟨2, 20, 82, 339⟩ (by decide) w89 w74

private theorem w147 : won 14 ⟨9, 72, 256, 682⟩ :=
  step ⟨9, 72, 256, 682⟩ ⟨4, 36, 128, 484⟩ (by decide) w146 w86

private theorem w148 : won 15 ⟨18, 127, 385, 873⟩ :=
  step ⟨18, 127, 385, 873⟩ ⟨9, 63, 192, 489⟩ (by decide) w147 w111

private theorem w149 : won 16 ⟨36, 219, 550, 1091⟩ :=
  step ⟨36, 219, 550, 1091⟩ ⟨18, 109, 275, 598⟩ (by decide) w148 w113

private theorem w150 : won 17 ⟨73, 365, 735, 750⟩ :=
  step ⟨73, 365, 735, 750⟩ ⟨36, 182, 367, 723⟩ (by decide) w149 w143

private theorem w151 : won 14 ⟨9, 73, 257, 561⟩ :=
  step ⟨9, 73, 257, 561⟩ ⟨4, 36, 128, 469⟩ (by decide) w92 w131

private theorem w152 : won 15 ⟨18, 128, 385, 752⟩ :=
  step ⟨18, 128, 385, 752⟩ ⟨9, 64, 192, 383⟩ (by decide) w111 w151

private theorem w153 : won 16 ⟨36, 219, 551, 1074⟩ :=
  step ⟨36, 219, 551, 1074⟩ ⟨18, 109, 275, 597⟩ (by decide) w148 w152

private theorem w154 : won 17 ⟨73, 365, 736, 732⟩ :=
  step ⟨73, 365, 736, 732⟩ ⟨36, 182, 368, 706⟩ (by decide) w153 w143

private theorem w155 : won 18 ⟨146, 584, 887, 595⟩ :=
  step ⟨146, 584, 887, 595⟩ ⟨73, 292, 443, 306⟩ (by decide) w150 w154

private theorem w156 : won 19 ⟨292, 876, 897, 310⟩ :=
  step ⟨292, 876, 897, 310⟩ ⟨146, 438, 448, 163⟩ (by decide) w145 w155

private theorem w157 : won 14 ⟨9, 73, 255, 591⟩ :=
  step ⟨9, 73, 255, 591⟩ ⟨4, 36, 127, 484⟩ (by decide) w146 w110

private theorem w158 : won 15 ⟨18, 127, 384, 888⟩ :=
  step ⟨18, 127, 384, 888⟩ ⟨9, 63, 192, 489⟩ (by decide) w87 w157

private theorem w159 : won 16 ⟨36, 219, 549, 1107⟩ :=
  step ⟨36, 219, 549, 1107⟩ ⟨18, 109, 274, 613⟩ (by decide) w158 w113

private theorem w160 : won 15 ⟨18, 128, 390, 672⟩ :=
  step ⟨18, 128, 390, 672⟩ ⟨9, 64, 195, 336⟩ (by decide) w123 w123

private theorem w161 : won 16 ⟨37, 219, 549, 411⟩ :=
  step ⟨37, 219, 549, 411⟩ ⟨18, 109, 280, 403⟩ (by decide) w160 w142

private theorem w162 : won 17 ⟨73, 365, 733, 785⟩ :=
  step ⟨73, 365, 733, 785⟩ ⟨36, 182, 366, 740⟩ (by decide) w159 w161

private theorem w163 : won 18 ⟨146, 584, 882, 688⟩ :=
  step ⟨146, 584, 882, 688⟩ ⟨73, 292, 441, 344⟩ (by decide) w162 w162

private theorem w164 : won 17 ⟨73, 365, 734, 768⟩ :=
  step ⟨73, 365, 734, 768⟩ ⟨36, 182, 367, 724⟩ (by decide) w149 w161

private theorem w165 : won 16 ⟨36, 220, 549, 971⟩ :=
  step ⟨36, 220, 549, 971⟩ ⟨18, 110, 274, 493⟩ (by decide) w113 w152

private theorem w166 : won 17 ⟨73, 366, 733, 632⟩ :=
  step ⟨73, 366, 733, 632⟩ ⟨36, 183, 366, 604⟩ (by decide) w165 w143

private theorem w167 : won 18 ⟨146, 585, 882, 518⟩ :=
  step ⟨146, 585, 882, 518⟩ ⟨73, 292, 441, 327⟩ (by decide) w164 w166

private theorem w168 : won 19 ⟨292, 877, 887, 319⟩ :=
  step ⟨292, 877, 887, 319⟩ ⟨146, 438, 443, 244⟩ (by decide) w163 w167

private theorem w169 : won 20 ⟨584, 1169, 615, 14⟩ :=
  step ⟨584, 1169, 615, 14⟩ ⟨292, 584, 312, 7⟩ (by decide) w156 w168

private theorem w170 : won 4 ⟨0, 0, 0, 14⟩ :=
  step ⟨0, 0, 0, 14⟩ ⟨0, 0, 0, 7⟩ (by decide) w5 w5

private theorem w171 : won 5 ⟨0, 0, 1, 24⟩ :=
  step ⟨0, 0, 1, 24⟩ ⟨0, 0, 0, 13⟩ (by decide) w170 w11

private theorem w172 : won 6 ⟨0, 0, 3, 41⟩ :=
  step ⟨0, 0, 3, 41⟩ ⟨0, 0, 1, 22⟩ (by decide) w171 w13

private theorem w173 : won 7 ⟨0, 0, 7, 70⟩ :=
  step ⟨0, 0, 7, 70⟩ ⟨0, 0, 3, 37⟩ (by decide) w172 w15

private theorem w174 : won 8 ⟨0, 1, 13, 100⟩ :=
  step ⟨0, 1, 13, 100⟩ ⟨0, 0, 6, 63⟩ (by decide) w173 w25

private theorem w175 : won 9 ⟨0, 3, 22, 152⟩ :=
  step ⟨0, 3, 22, 152⟩ ⟨0, 1, 11, 89⟩ (by decide) w174 w27

private theorem w176 : won 10 ⟨0, 7, 37, 223⟩ :=
  step ⟨0, 7, 37, 223⟩ ⟨0, 3, 18, 133⟩ (by decide) w175 w33

private theorem w177 : won 11 ⟨1, 12, 62, 266⟩ :=
  step ⟨1, 12, 62, 266⟩ ⟨0, 6, 31, 192⟩ (by decide) w176 w50

private theorem w178 : won 12 ⟨2, 22, 103, 419⟩ :=
  step ⟨2, 22, 103, 419⟩ ⟨1, 11, 51, 214⟩ (by decide) w177 w60

private theorem w179 : won 13 ⟨4, 41, 164, 610⟩ :=
  step ⟨4, 41, 164, 610⟩ ⟨2, 20, 82, 337⟩ (by decide) w178 w74

private theorem w180 : won 14 ⟨9, 72, 256, 680⟩ :=
  step ⟨9, 72, 256, 680⟩ ⟨4, 36, 128, 482⟩ (by decide) w179 w86

private theorem w181 : won 15 ⟨18, 127, 384, 887⟩ :=
  step ⟨18, 127, 384, 887⟩ ⟨9, 63, 192, 488⟩ (by decide) w180 w157

private theorem w182 : won 16 ⟨36, 219, 549, 1106⟩ :=
  step ⟨36, 219, 549, 1106⟩ ⟨18, 109, 274, 612⟩ (by decide) w181 w113

private theorem w183 : won 17 ⟨73, 365, 733, 784⟩ :=
  step ⟨73, 365, 733, 784⟩ ⟨36, 182, 366, 739⟩ (by decide) w182 w161

private theorem w184 : won 18 ⟨146, 584, 882, 687⟩ :=
  step ⟨146, 584, 882, 687⟩ ⟨73, 292, 441, 343⟩ (by decide) w183 w162

private theorem w185 : won 19 ⟨292, 877, 887, 318⟩ :=
  step ⟨292, 877, 887, 318⟩ ⟨146, 438, 443, 243⟩ (by decide) w184 w167

private theorem w186 : won 15 ⟨18, 127, 384, 889⟩ :=
  step ⟨18, 127, 384, 889⟩ ⟨9, 63, 192, 490⟩ (by decide) w147 w157

private theorem w187 : won 16 ⟨36, 219, 549, 1108⟩ :=
  step ⟨36, 219, 549, 1108⟩ ⟨18, 109, 274, 614⟩ (by decide) w186 w113

private theorem w188 : won 14 ⟨9, 73, 258, 546⟩ :=
  step ⟨9, 73, 258, 546⟩ ⟨4, 36, 129, 455⟩ (by decide) w116 w131

private theorem w189 : won 15 ⟨18, 128, 389, 688⟩ :=
  step ⟨18, 128, 389, 688⟩ ⟨9, 64, 194, 351⟩ (by decide) w188 w123

private theorem w190 : won 16 ⟨37, 219, 548, 428⟩ :=
  step ⟨37, 219, 548, 428⟩ ⟨18, 109, 279, 419⟩ (by decide) w189 w142

private theorem w191 : won 17 ⟨73, 365, 732, 804⟩ :=
  step ⟨73, 365, 732, 804⟩ ⟨36, 182, 366, 742⟩ (by decide) w187 w190

private theorem w192 : won 16 ⟨36, 220, 548, 988⟩ :=
  step ⟨36, 220, 548, 988⟩ ⟨18, 110, 274, 494⟩ (by decide) w113 w113

private theorem w193 : won 17 ⟨73, 366, 731, 668⟩ :=
  step ⟨73, 366, 731, 668⟩ ⟨36, 183, 365, 622⟩ (by decide) w192 w161

private theorem w194 : won 18 ⟨146, 585, 878, 594⟩ :=
  step ⟨146, 585, 878, 594⟩ ⟨73, 292, 439, 365⟩ (by decide) w191 w193

private theorem w195 : won 19 ⟨292, 878, 878, 310⟩ :=
  step ⟨292, 878, 878, 310⟩ ⟨146, 439, 439, 155⟩ (by decide) w194 w194

private theorem w196 : won 20 ⟨584, 1171, 594, 34⟩ :=
  step ⟨584, 1171, 594, 34⟩ ⟨292, 585, 301, 25⟩ (by decide) w185 w195

private theorem w197 : won 21 ⟨1168, 1172, 37, 11⟩ :=
  step ⟨1168, 1172, 37, 11⟩ ⟨584, 585, 28, 5⟩ (by decide) w169 w196

private theorem w198 : won 3 ⟨0, 0, 0, 6⟩ :=
  step ⟨0, 0, 0, 6⟩ ⟨0, 0, 0, 3⟩ (by decide) w3 w3

private theorem w199 : won 4 ⟨0, 0, 0, 12⟩ :=
  step ⟨0, 0, 0, 12⟩ ⟨0, 0, 0, 6⟩ (by decide) w198 w198

private theorem w200 : won 5 ⟨0, 0, 1, 22⟩ :=
  step ⟨0, 0, 1, 22⟩ ⟨0, 0, 0, 11⟩ (by decide) w199 w11

private theorem w201 : won 6 ⟨0, 0, 3, 39⟩ :=
  step ⟨0, 0, 3, 39⟩ ⟨0, 0, 1, 20⟩ (by decide) w200 w13

private theorem w202 : won 7 ⟨0, 0, 7, 68⟩ :=
  step ⟨0, 0, 7, 68⟩ ⟨0, 0, 3, 35⟩ (by decide) w201 w15

private theorem w203 : won 8 ⟨0, 1, 13, 98⟩ :=
  step ⟨0, 1, 13, 98⟩ ⟨0, 0, 6, 61⟩ (by decide) w202 w25

private theorem w204 : won 9 ⟨0, 3, 22, 150⟩ :=
  step ⟨0, 3, 22, 150⟩ ⟨0, 1, 11, 87⟩ (by decide) w203 w27

private theorem w205 : won 10 ⟨0, 7, 37, 221⟩ :=
  step ⟨0, 7, 37, 221⟩ ⟨0, 3, 18, 131⟩ (by decide) w204 w33

private theorem w206 : won 11 ⟨1, 12, 62, 264⟩ :=
  step ⟨1, 12, 62, 264⟩ ⟨0, 6, 31, 190⟩ (by decide) w205 w50

private theorem w207 : won 12 ⟨2, 22, 103, 417⟩ :=
  step ⟨2, 22, 103, 417⟩ ⟨1, 11, 51, 212⟩ (by decide) w206 w60

private theorem w208 : won 13 ⟨4, 41, 164, 608⟩ :=
  step ⟨4, 41, 164, 608⟩ ⟨2, 20, 82, 335⟩ (by decide) w207 w74

private theorem w209 : won 14 ⟨9, 72, 256, 678⟩ :=
  step ⟨9, 72, 256, 678⟩ ⟨4, 36, 128, 480⟩ (by decide) w208 w86

private theorem w210 : won 15 ⟨18, 127, 384, 885⟩ :=
  step ⟨18, 127, 384, 885⟩ ⟨9, 63, 192, 486⟩ (by decide) w209 w157

private theorem w211 : won 16 ⟨36, 219, 549, 1104⟩ :=
  step ⟨36, 219, 549, 1104⟩ ⟨18, 109, 274, 610⟩ (by decide) w210 w113

private theorem w212 : won 17 ⟨73, 365, 733, 782⟩ :=
  step ⟨73, 365, 733, 782⟩ ⟨36, 182, 366, 737⟩ (by decide) w211 w161

private theorem w213 : won 4 ⟨0, 0, 0, 13⟩ :=
  step ⟨0, 0, 0, 13⟩ ⟨0, 0, 0, 6⟩ (by decide) w198 w5

private theorem w214 : won 5 ⟨0, 0, 1, 23⟩ :=
  step ⟨0, 0, 1, 23⟩ ⟨0, 0, 0, 12⟩ (by decide) w213 w11

private theorem w215 : won 6 ⟨0, 0, 3, 40⟩ :=
  step ⟨0, 0, 3, 40⟩ ⟨0, 0, 1, 21⟩ (by decide) w214 w13

private theorem w216 : won 7 ⟨0, 0, 7, 69⟩ :=
  step ⟨0, 0, 7, 69⟩ ⟨0, 0, 3, 36⟩ (by decide) w215 w15

private theorem w217 : won 8 ⟨0, 1, 13, 99⟩ :=
  step ⟨0, 1, 13, 99⟩ ⟨0, 0, 6, 62⟩ (by decide) w216 w25

private theorem w218 : won 9 ⟨0, 3, 22, 151⟩ :=
  step ⟨0, 3, 22, 151⟩ ⟨0, 1, 11, 88⟩ (by decide) w217 w27

private theorem w219 : won 10 ⟨0, 7, 37, 222⟩ :=
  step ⟨0, 7, 37, 222⟩ ⟨0, 3, 18, 132⟩ (by decide) w218 w33

private theorem w220 : won 11 ⟨1, 12, 62, 265⟩ :=
  step ⟨1, 12, 62, 265⟩ ⟨0, 6, 31, 191⟩ (by decide) w219 w50

private theorem w221 : won 12 ⟨2, 22, 103, 418⟩ :=
  step ⟨2, 22, 103, 418⟩ ⟨1, 11, 51, 213⟩ (by decide) w220 w60

private theorem w222 : won 13 ⟨4, 41, 164, 609⟩ :=
  step ⟨4, 41, 164, 609⟩ ⟨2, 20, 82, 336⟩ (by decide) w221 w74

private theorem w223 : won 14 ⟨9, 72, 256, 679⟩ :=
  step ⟨9, 72, 256, 679⟩ ⟨4, 36, 128, 481⟩ (by decide) w222 w86

private theorem w224 : won 15 ⟨18, 127, 384, 886⟩ :=
  step ⟨18, 127, 384, 886⟩ ⟨9, 63, 192, 487⟩ (by decide) w223 w157

private theorem w225 : won 16 ⟨36, 219, 549, 1105⟩ :=
  step ⟨36, 219, 549, 1105⟩ ⟨18, 109, 274, 611⟩ (by decide) w224 w113

private theorem w226 : won 17 ⟨73, 365, 733, 783⟩ :=
  step ⟨73, 365, 733, 783⟩ ⟨36, 182, 366, 738⟩ (by decide) w225 w161

private theorem w227 : won 18 ⟨146, 584, 882, 683⟩ :=
  step ⟨146, 584, 882, 683⟩ ⟨73, 292, 441, 341⟩ (by decide) w212 w226

private theorem w228 : won 19 ⟨292, 877, 887, 314⟩ :=
  step ⟨292, 877, 887, 314⟩ ⟨146, 438, 443, 239⟩ (by decide) w227 w167

private theorem w229 : won 20 ⟨584, 1171, 594, 30⟩ :=
  step ⟨584, 1171, 594, 30⟩ ⟨292, 585, 301, 21⟩ (by decide) w228 w195

private theorem w230 : won 17 ⟨73, 365, 733, 786⟩ :=
  step ⟨73, 365, 733, 786⟩ ⟨36, 182, 366, 741⟩ (by decide) w187 w161

private theorem w231 : won 18 ⟨146, 584, 883, 671⟩ :=
  step ⟨146, 584, 883, 671⟩ ⟨73, 292, 441, 344⟩ (by decide) w230 w164

private theorem w232 : won 19 ⟨292, 877, 888, 301⟩ :=
  step ⟨292, 877, 888, 301⟩ ⟨146, 438, 444, 227⟩ (by decide) w231 w167

private theorem w233 : won 20 ⟨584, 1171, 595, 16⟩ :=
  step ⟨584, 1171, 595, 16⟩ ⟨292, 585, 302, 8⟩ (by decide) w232 w195

private theorem w234 : won 21 ⟨1168, 1174, 15, 31⟩ :=
  step ⟨1168, 1174, 15, 31⟩ ⟨584, 587, 7, 22⟩ (by decide) w229 w233


private theorem won_iff (k : ℕ) (s : Pos) : won k s ↔ @Win 3 k (vec s) := Iff.rfl

private theorem refutation : ¬ (type_of% @OMA.S_mo_165093.main) := by
  intro h
  let x : Pos := ⟨1168,5,21,0⟩
  let s : Pos := ⟨2336,10,42,0⟩
  let q : Pos := ⟨1168,4,31,0⟩
  have doubled : (fun i => 2*vec x i) = vec s := by
    funext i; fin_cases i <;> rfl
  have hy : yes s q = ⟨1168,1172,37,11⟩ := by norm_num [yes,s,q]
  have hn : no s q = ⟨1168,1174,15,31⟩ := by norm_num [no,s,q]
  have hb : yes s x = ⟨1168,1173,26,21⟩ := by norm_num [yes,s,x]
  have alt : ∃ f : Fin 4 → ℕ, f ≤ (fun i => 2*vec x i) ∧
      Win 21 (yesState (fun i => 2*vec x i) f) ∧
      Win 21 (noState (fun i => 2*vec x i) f) := by
    rw [doubled]
    refine ⟨vec q,legal_vec.mpr (by change legal ⟨2336,10,42,0⟩ ⟨1168,4,31,0⟩; decide),?_,?_⟩
    · rw [yes_vec,hy]; exact (won_iff 21 _).mp w197
    · rw [no_vec,hn]; exact (won_iff 21 _).mp w234
  have hbalanced := (h 3 (vec x) 21 alt).1
  rw [doubled,yes_vec,hb] at hbalanced
  exact balanced_loses ((won_iff 21 _).mpr hbalanced)

end EvenSplitRefutation

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165093.main) :=
  EvenSplitRefutation.refutation
