import OMAStatements.S_mo_326340
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Lucas

open OMA.S_mo_326340 Finset

namespace BarProof

lemma bc : ∀ n k, binom n k = Nat.choose n k
  | n, 0 => by simp [binom]
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
    rw [binom, Nat.choose_succ_succ, bc n k, bc n (k+1)]

lemma sums (n : ℕ) (f : ℕ → ℤ) : intSum n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, ih, sum_range_succ]

lemma gamma (k m : ℕ) : divPowPow (gammaBasis 1) k m = (fact k : ℤ) * gammaBasis k m := by
  induction k generalizing m with
  | zero => simp [divPowPow, fact]
  | succ k ih =>
    rw [divPowPow, divPowMul, sums]
    rw [sum_eq_single 1]
    · rw [ih, bc, Nat.choose_one_right]
      cases m <;> simp [gammaBasis, fact]
      split <;> simp_all
    · intro i _ hi
      simp [gammaBasis, hi]
    · intro h
      simp at h
      simp [h, bc]

lemma gcd_eq (k i : ℕ) : binomGcdAux k i = (Icc 1 i).gcd k.choose := by
  induction i with
  | zero => simp [binomGcdAux]
  | succ i ih =>
    have h : Icc 1 (i+1) = insert (i+1) (Icc 1 i) := by
      ext j
      simp only [mem_insert, mem_Icc]
      omega
    rw [h, gcd_insert, binomGcdAux, ih, bc, Nat.gcd_comm]
    rfl

lemma pp (p r : ℕ) (hp : IsPrime p) (hr : 1 ≤ r) : binomGcd (p^r) = p := by
  have P := Nat.prime_def.mpr hp
  have H := (isPrimePow_nat_iff (p^r)).mpr ⟨p, r, P, hr, rfl⟩
  rw [binomGcd, gcd_eq, Choose.gcd_choose_eq_minFac_of_isPrimePow H]
  exact (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime H.ne_one) P).mp
    ((Nat.minFac_prime H.ne_one).dvd_of_dvd_pow (Nat.minFac_dvd _))

lemma mixed (k p q : ℕ) (hk : 2 ≤ k) (hp : IsPrime p) (hq : IsPrime q)
    (hne : p ≠ q) (a : p ∣ k) (b : q ∣ k) : binomGcd k = 1 := by
  rw [binomGcd, gcd_eq]
  apply Choose.gcd_choose_eq_one_of_not_isPrimePow hk
  intro H
  obtain ⟨l,r,hl,_,rfl⟩ := (isPrimePow_nat_iff k).mp H
  apply hne
  exact ((Nat.prime_dvd_prime_iff_eq (Nat.prime_def.mpr hp) hl).mp
    ((Nat.prime_def.mpr hp).dvd_of_dvd_pow a)).trans
    ((Nat.prime_dvd_prime_iff_eq (Nat.prime_def.mpr hq) hl).mp
      ((Nat.prime_def.mpr hq).dvd_of_dvd_pow b)).symm

def S (a : ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  ∑ i ∈ range (a-1), (a.choose (i+1) : ℤ) * f (i+1) (a-(i+1))

lemma Scongr {a : ℕ} {f g : ℕ → ℕ → ℤ}
    (h : ∀ i j, 1 ≤ i → 1 ≤ j → i + j = a → f i j = g i j) :
    S a f = S a g := by
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [h _ _ (by omega) (by omega) (by omega)]

lemma Sz {a : ℕ} {f : ℕ → ℕ → ℤ}
    (h : ∀ i j, 1 ≤ i → 1 ≤ j → i + j = a → f i j = 0) : S a f = 0 := by
  rw [Scongr (g := fun _ _ => 0) h]
  simp [S]

lemma coassoc (a : ℕ) (f : ℕ → ℕ → ℕ → ℤ) :
    S a (fun u v => S u (fun i j => f i j v)) =
    S a (fun i w => S w (fun j v => f i j v)) := by
  simp only [S, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2, x.1 - (x.2+1)⟩)
    (fun x _ => ⟨x.1+x.2+1, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma, mem_range] at *
    omega
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma, mem_range] at *
    omega
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma, mem_range] at h
    dsimp
    congr 1
    omega
  · rintro ⟨i,j⟩ h
    dsimp
    congr 1
    omega
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma, mem_range] at h
    dsimp
    rw [← mul_assoc, ← mul_assoc, ← Nat.cast_mul, Nat.choose_mul (by omega), Nat.cast_mul,
      show i+1-(j+1) = i-(j+1)+1 by omega,
      show a-(j+1)-(i-(j+1)+1) = a-(i+1) by omega]

lemma sign (n : ℕ) : altSign (n+1) = -altSign n := by
  unfold altSign
  split_ifs <;> omega

def tailC (f : BarChain) (a : ℕ) : BarChain := fun w => f (a :: w)

lemma dc (f : BarChain) (a : ℕ) (w : List ℕ) :
    barDiff f (a::w) = -S a (fun i j => f (i::j::w)) - barDiff (tailC f a) w := by
  simp only [barDiff, sums, List.length_cons, bc]
  rw [sum_range_succ']
  simp only [getNat, OMA.S_mo_326340.splitAt, tailC, sign, neg_mul, sum_neg_distrib]
  simp only [altSign, Nat.zero_mod, ↓reduceIte, one_mul, S]
  ring

lemma dnil (f : BarChain) : barDiff f [] = 0 := rfl

lemma dd (f : BarChain) (w : List ℕ) : barDiff (barDiff f) w = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    have t : tailC (barDiff f) a = fun l =>
        -S a (fun i j => f (i::j::l)) - barDiff (tailC f a) l := by
      funext l
      exact dc f a l
    have e : barDiff (tailC (barDiff f) a) w =
        -S a (fun i j => barDiff (tailC (tailC f i) j) w) - barDiff (barDiff (tailC f a)) w := by
      rw [t]
      simp only [barDiff, sums, S, tailC, mul_sub, sum_sub_distrib,
        mul_neg, sum_neg_distrib, mul_sum]
      congr 2
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intros
      ring
    rw [dc, e, ih]
    have h : S a (fun i j => barDiff f (i::j::w)) =
        S a (fun i j => barDiff (tailC (tailC f i) j) w) := by
      simp only [dc, tailC]
      have h' := coassoc a (fun i j k => f (i::j::k::w))
      simp only [S, mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib] at *
      omega
    rw [h]
    ring

lemma swapS (a : ℕ) (f : ℕ → ℕ → ℤ) :
    S a (fun i j => f j i) = S a f := by
  refine sum_bij' (fun i _ => a-(i+1)-1) (fun i _ => a-(i+1)-1)
    ?_ ?_ ?_ ?_ ?_
  all_goals intro i hi; simp only [mem_range] at *
  all_goals try omega
  rw [show a-(i+1)-1+1 = a-(i+1) by omega, Nat.choose_symm (by omega),
    show a-(a-(i+1)) = i+1 by omega]

abbrev R := ℕ → List ℕ → ℤ

lemma rd (g : R) (a : ℕ) (ha : a ≠ 0) (w : List ℕ) :
    resBarDiff g a w = S a (fun i j => g i (j::w)) + g 0 (a::w) + barDiff (g a) w := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  rw [resBarDiff, sums, sum_range_succ, ← swapS]
  simp [S, bc]

lemma rz (g : R) (w : List ℕ) : resBarDiff g 0 w = barDiff (g 0) w := by
  simp [resBarDiff, intSum]

lemma rr (g : R) (a : ℕ) (w : List ℕ) : resBarDiff (resBarDiff g) a w = 0 := by
  by_cases ha : a = 0
  · rw [ha, rz, show resBarDiff g 0 = barDiff (g 0) from funext (rz g)]
    exact dd (g 0) w
  let F : BarChain := fun l => match l with
    | [] => 0
    | i::t => g i t
  have e (i : ℕ) (hi : i ≠ 0) (t : List ℕ) :
      resBarDiff g i t = g 0 (i::t) - barDiff F (i::t) := by
    rw [rd g i hi, dc]
    change _ = g 0 (i::t) - (-S i (fun j k => g j (k::t)) - barDiff (g i) t)
    ring
  have sub (f h : BarChain) : barDiff (fun l => f l - h l) w = barDiff f w - barDiff h w := by
    simp only [barDiff, sums, mul_sub, sum_sub_distrib]
  rw [rd _ a ha, rz, show resBarDiff g a =
    fun l => tailC (g 0) a l - tailC (barDiff F) a l from funext (e a ha), sub]
  rw [Scongr (g := fun i j => g 0 (i::j::w) - barDiff F (i::j::w))
    (fun i j hi _ _ => e i (by omega) _), dc (g 0)]
  have h := dd F (a::w)
  rw [dc] at h
  simp only [S, mul_sub, sum_sub_distrib] at *
  omega

lemma hom (p : ℕ) (g : R) (hg : ∀ m w, ¬ (w.length = p ∧ AllPos w) → g m w = 0)
    (a : ℕ) (w : List ℕ) (h : a ≠ 0 ∨ w ≠ []) :
    resBarDiff (resBarHomotopy g) a w + resBarHomotopy (resBarDiff g) a w = g a w := by
  cases a with
  | succ a =>
    rw [rd _ _ (by omega), Sz (by intro i j hi _ _; cases i <;> first | omega | rfl)]
    simp [resBarHomotopy, barDiff, sums]
  | zero =>
    rw [rz]
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [dc (resBarHomotopy g 0)]
      by_cases hb : b = 0
      · subst b
        rw [hg 0 (0::w) (by simp [AllPos])]
        simp [S, tailC, resBarHomotopy, barDiff, sums]
      have hb' : 1 ≤ b := by omega
      rw [Scongr (g := fun i j => g i (j::w)) (by
        intro i j hi _ _
        simp [resBarHomotopy, hi])]
      have t : tailC (resBarHomotopy g 0) b = g b := by
        funext l
        simp [tailC, resBarHomotopy, hb']
      rw [t]
      simp only [resBarHomotopy, if_pos hb', rd g b hb]
      ring

def twist (f : BarChain) : BarChain := fun w => altSign (w.length+1) * f (w ++ [1])

lemma dt (f : BarChain) (w : List ℕ) : barDiff (twist f) w = -twist (barDiff f) w := by
  induction w generalizing f with
  | nil => simp [twist, dc, dnil, S]
  | cons a w ih =>
    have t : tailC (twist f) a = fun l => -twist (tailC f a) l := by
      funext l
      simp only [tailC, twist, List.length_cons, List.cons_append, sign, neg_mul, neg_neg]
    have neg (g : BarChain) : barDiff (fun l => -g l) w = -barDiff g w := by
      simp only [barDiff, sums, mul_neg, sum_neg_distrib]
    rw [dc, t, neg, ih]
    simp only [twist, List.length_cons, List.cons_append, dc, sign, S, mul_sum, mul_sub,
      mul_neg, neg_mul, neg_neg, sum_neg_distrib]
    ring_nf
    simp [mul_comm]

lemma ee (c : EvenBarChain) (w : List ℕ) :
    (evenBarDiff (evenBarDiff c)).1 w = 0 ∧ (evenBarDiff (evenBarDiff c)).2 w = 0 := by
  refine ⟨dd c.1 w, ?_⟩
  have add (g h : BarChain) : barDiff (barAdd g h) w = barDiff g w + barDiff h w := by
    simp only [barDiff, barAdd, sums, mul_add, sum_add_distrib]
  change barDiff (barAdd (barDiff c.2) (twist c.1)) w + twist (barDiff c.1) w = 0
  rw [add, dd, dt]
  ring

lemma witnessD (f : BarChain) (w : List ℕ) (h : barDiff f w ≠ 0) :
    ∃ l, f l ≠ 0 ∧ l.length = w.length + 1 ∧ listSum l = listSum w ∧
        (AllPos l → AllPos w) := by
  induction w generalizing f with
  | nil => exact (h rfl).elim
  | cons a w ih =>
    rw [dc] at h
    by_cases he : barDiff (tailC f a) w = 0
    · by_contra! hn
      apply h
      rw [he, Sz, neg_zero, sub_zero]
      intro i j hi hj hij
      by_contra hne
      have hh := hn (i::j::w) hne rfl (by simp [listSum, ← add_assoc, hij])
      simp only [AllPos] at hh
      exact hh.2 ⟨by omega, hh.1.2.2⟩
    · obtain ⟨l,hl,e,s,t⟩ := ih _ he
      exact ⟨a::l, hl, by simp [e], by simp [listSum,s], fun hp => ⟨hp.1,t hp.2⟩⟩

lemma degD {p k : ℕ} {f : BarChain} (h : BarInDeg (p+1) k f) :
    BarInDeg p k (barDiff f) := by
  intro w hw
  by_contra hn
  obtain ⟨l,hl,e,s,t⟩ := witnessD f w hn
  obtain ⟨u,v,b⟩ := show IsComp (p+1) k l from by_contra (fun bad => hl (h l bad))
  exact hw ⟨by omega, s.symm.trans v, t b⟩

lemma degE {p k : ℕ} {c : EvenBarChain} (h : EvenBarInDeg (p+1) (k+1) c) :
    EvenBarInDeg p (k+1) (evenBarDiff c) := by
  simp only [EvenBarInDeg, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at *
  refine ⟨degD h.1, ?_⟩
  intro w hw
  have hn : ¬ IsComp (p+1) (k+1) (w ++ [1]) := by
    have aux (l : List ℕ) : listSum (l ++ [1]) = listSum l + 1 ∧
        (AllPos (l ++ [1]) → AllPos l) := by
      induction l with
      | nil => simp [listSum, AllPos]
      | cons a l ih =>
        simp only [List.cons_append, listSum, AllPos, ih.1, add_assoc]
        exact ⟨trivial, fun t => ⟨t.1, ih.2 t.2⟩⟩
    rintro ⟨e,s,b⟩
    simp at e
    rw [(aux w).1] at s
    exact hw ⟨e, by omega, (aux w).2 b⟩
  simp only [evenBarDiff, degD h.2 w hw, h.1 _ hn, mul_zero, add_zero]

lemma lower (w : List ℕ) (h : AllPos w) : w.length ≤ listSum w := by
  induction w with
  | nil => simp
  | cons a l ih =>
    simp only [AllPos] at h
    simp only [List.length_cons, listSum]
    specialize ih h.2
    omega

def Z : BarChain := fun _ => 0
lemma zdeg (p k : ℕ) : BarInDeg p k Z := fun _ _ => rfl
lemma dz (w : List ℕ) : barDiff Z w = 0 := by simp [barDiff, sums, Z]

def pt (l : List ℕ) (z : ℤ) : BarChain := fun w => if w = l then z else 0
lemma ptdeg {p k : ℕ} {l : List ℕ} (h : IsComp p k l) (z : ℤ) : BarInDeg p k (pt l z) := by
  intro w hw
  exact if_neg (by rintro rfl; contradiction)

lemma extD {p k : ℕ} {f g : BarChain} (hf : BarInDeg p k f) (hg : BarInDeg p k g)
    (h : ∀ w, IsComp p k w → f w = g w) : ∀ w, f w = g w := by
  intro w
  by_cases hw : IsComp p k w
  · exact h w hw
  rw [hf w hw, hg w hw]

lemma c0 {k : ℕ} {w : List ℕ} (h : IsComp 0 k w) : w = [] ∧ k = 0 := by
  obtain ⟨a,b,_⟩ := h
  simp at a
  subst w
  exact ⟨rfl,b.symm⟩

lemma c1 {k : ℕ} {w : List ℕ} (h : IsComp 1 k w) : w = [k] ∧ 1 ≤ k := by
  obtain ⟨a,b,d⟩ := h
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp a
  simp [listSum] at b
  exact ⟨by rw [b], b ▸ d.1⟩

lemma c2 {k : ℕ} {w : List ℕ} (h : IsComp 2 k w) :
    ∃ i j, w = [i,j] ∧ i+j = k ∧ 1 ≤ i ∧ 1 ≤ j := by
  match w with
  | i::j::l =>
    simp [IsComp, listSum, AllPos] at h
    obtain ⟨rfl,s,t,u⟩ := h
    exact ⟨i,j,rfl,by simpa [listSum] using s,t,u.1⟩
  | [] | [_] => simp [IsComp] at h

lemma singleD (f : BarChain) (a : ℕ) :
    barDiff f [a] = -S a (fun i j => f [i,j]) := by rw [dc, dnil, sub_zero]

def lin (k n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range n, (k.choose (i+1) : ℤ) * f i

lemma bez (k n : ℕ) (z : ℤ) : (binomGcdAux k n : ℤ) ∣ z ↔ ∃ f, lin k n f = z := by
  induction n generalizing z with
  | zero => simp [lin, binomGcdAux, eq_comm]
  | succ n ih =>
    rw [binomGcdAux, bc]
    let a := binomGcdAux k n
    let b := k.choose (n+1)
    constructor
    · rintro ⟨q,rfl⟩
      obtain ⟨f,hf⟩ := (ih (a * (Nat.gcdA a b * q))).mp (dvd_mul_right _ _)
      refine ⟨fun i => if i = n then Nat.gcdB a b * q else f i, ?_⟩
      unfold lin
      rw [sum_range_succ, Nat.gcd_eq_gcd_ab]
      simp only [↓reduceIte]
      have h : (∑ i ∈ range n, (k.choose (i+1) : ℤ) *
          (if i = n then Nat.gcdB a b * q else f i)) = lin k n f := by
        apply sum_congr rfl
        intro i hi
        rw [if_neg (mem_range.mp hi).ne]
      rw [h, hf]
      dsimp [a,b]
      ring
    · rintro ⟨f,rfl⟩
      rw [lin, sum_range_succ]
      apply dvd_add
      · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b))
          ((ih (lin k n f)).mpr ⟨f,rfl⟩)
      · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)) _

lemma divides (g : BarChain) (k : ℕ) : (binomGcd k : ℤ) ∣ barDiff g [k] := by
  rw [singleD, dvd_neg, binomGcd, bez]
  exact ⟨fun i => g [i+1,k-(i+1)],rfl⟩

def pairC (k : ℕ) (f : ℕ → ℤ) : BarChain := fun l =>
  match l with
  | [i,j] => if 1 ≤ i ∧ 1 ≤ j ∧ i+j = k then f (i-1) else 0
  | _ => 0

lemma pairDeg (k : ℕ) (f : ℕ → ℤ) : BarInDeg 2 k (pairC k f) := by
  rintro (_|⟨i,_|⟨j,_|l⟩⟩) h <;> try rfl
  simp [pairC]
  intros
  exfalso
  apply h
  simp [IsComp, listSum, AllPos, *]

lemma dpair (k : ℕ) (f : ℕ → ℤ) : barDiff (pairC k f) [k] = -lin k (k-1) f := by
  rw [singleD]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  simp [pairC, show 1 ≤ k-(i+1) by omega, show i+1+(k-(i+1)) = k by omega]

lemma realize (k : ℕ) (z : ℤ) (h : (binomGcd k : ℤ) ∣ z) :
    ∃ g, BarInDeg 2 k g ∧ barDiff g [k] = z := by
  obtain ⟨f,hf⟩ := (bez k (k-1) (-z)).mp (dvd_neg.mpr h)
  exact ⟨pairC k f, pairDeg k f, by rw [dpair,hf,neg_neg]⟩

lemma adjust (k : ℕ) (hk : 3 ≤ k) (z y : ℤ) (h : (binomGcd k : ℤ) ∣ z) :
    ∃ g, BarInDeg 2 k g ∧ barDiff g [k] = z ∧ g [k-1,1] = y := by
  obtain ⟨f,hf⟩ := (bez k (k-1) (-z)).mp (dvd_neg.mpr h)
  let d := y - f (k-2)
  let t (j i : ℕ) : ℤ := if i = j then d else 0
  let g (i : ℕ) := f i + t (k-2) i - t 0 i
  refine ⟨pairC k g, pairDeg k g, ?_, ?_⟩
  · have eq : k.choose (k-2+1) = k.choose 1 := by
      rw [show k-2+1 = k-1 by omega, Nat.choose_symm (by omega)]
    rw [dpair]
    unfold lin at *
    simp only [g, t, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, hf, mul_ite, mul_zero,
      sum_ite_eq', mem_range, if_pos (show k-2 < k-1 by omega),
      if_pos (show 0 < k-1 by omega), eq]
    ring
  · simp [pairC, show 1 ≤ k-1 by omega, show k-1+1 = k by omega, g,t,d,
      show k-1-1 = k-2 by omega, show k-2 ≠ 0 by omega]

lemma iso {C : Type} {add : C → C → C} {cy bd : C → Prop} {m : ℕ} (φ : C → ℤ)
    (ha : ∀ f g, φ (add f g) = φ f + φ g)
    (hb : ∀ f, cy f → (bd f ↔ (m : ℤ) ∣ φ f))
    (hs : ∀ z, ∃ f, cy f ∧ φ f = z) : HomologyIsoZMod add cy bd m := by
  unfold HomologyIsoZMod
  split
  · intro f h
    apply (hb f h).mpr
    simp [*]
  · exact ⟨φ,ha,hb,hs⟩

lemma zeroB {p k : ℕ} {f : BarChain} (h : ∀ w, f w = 0) : BarIsBoundary p k f :=
  ⟨Z,zdeg _ _, fun w => (dz w).trans (h w).symm⟩

lemma ezeroB {p k : ℕ} {f : EvenBarChain} (h : ∀ w, f.1 w = 0)
    (t : ∀ w, f.2 w = 0) : EvenBarIsBoundary p k f := by
  refine ⟨(Z,Z), ⟨zdeg _ _, ?_⟩, fun w => (dz w).trans (h w).symm, ?_⟩
  · split
    · exact fun _ => rfl
    · exact zdeg _ _
  · intro w
    simp only [evenBarDiff, dz, t]
    simp [Z]

lemma van {p k : ℕ} {f : BarChain} (hf : BarInDeg p k f) (h : k < p) :
    ∀ w, f w = 0 := by
  intro w
  apply hf
  rintro ⟨rfl,rfl,hp⟩
  exact h.not_ge (lower w hp)

lemma atZero {k : ℕ} {f : BarChain} (hf : BarInDeg 0 k f) (h : 1 ≤ k) :
    ∀ w, f w = 0 := by
  intro w
  apply hf
  intro hw
  have := (c0 hw).2
  omega

lemma bottom {f : BarChain} (hf : BarInDeg 0 0 f) : BarIsCycle 0 0 f := by
  refine ⟨hf,fun w => ?_⟩
  by_contra hn
  obtain ⟨l,hl,e,_,_⟩ := witnessD _ _ hn
  exact hl (hf l (fun t => by have := t.1; omega))

lemma o00 : HomologyIsoZMod barAdd (BarIsCycle 0 0) (BarIsBoundary 0 0) 0 := by
  refine iso (fun f => f []) (fun _ _ => rfl) ?_ (fun z =>
    ⟨pt [] z, bottom (ptdeg (by simp [IsComp, listSum, AllPos]) z), by simp [pt]⟩)
  intro f hf
  simp only [Nat.cast_zero, zero_dvd_iff]
  constructor
  · rintro ⟨g,_,hg⟩
    exact (hg []).symm
  · intro h
    apply zeroB
    apply extD hf.1 (zdeg 0 0)
    intro w hw
    rw [(c0 hw).1]
    exact h

lemma oneCy {k : ℕ} {f : BarChain} (h : BarInDeg 1 k f) (hk : 1 ≤ k) :
    BarIsCycle 1 k f := ⟨h, atZero (degD h) hk⟩

lemma basis1 (k : ℕ) (hk : 1 ≤ k) (z : ℤ) : BarInDeg 1 k (pt [k] z) :=
  ptdeg (by simp [IsComp, listSum, AllPos,hk]) z

lemma o1 (k : ℕ) (hk : 1 ≤ k) :
    HomologyIsoZMod barAdd (BarIsCycle 1 k) (BarIsBoundary 1 k) (binomGcd k) := by
  refine iso (fun f => f [k]) (fun _ _ => rfl) ?_ (fun z =>
    ⟨pt [k] z, oneCy (basis1 k hk z) hk, by simp [pt]⟩)
  intro f hf
  constructor
  · rintro ⟨g,_,hg⟩
    rw [← hg]
    exact divides g k
  · intro h
    obtain ⟨g,d,e⟩ := realize k _ h
    refine ⟨g,d,extD (degD d) hf.1 ?_⟩
    intro w hw
    rw [(c1 hw).1]
    exact e

lemma e00 : HomologyIsoZMod evenBarAdd (EvenBarIsCycle 0 0) (EvenBarIsBoundary 0 0) 0 := by
  refine iso (fun f => f.1 []) (fun _ _ => rfl) ?_ ?_
  · intro f hf
    simp only [Nat.cast_zero, zero_dvd_iff]
    constructor
    · rintro ⟨g,_,hg,_⟩
      exact (hg []).symm
    · intro h
      apply ezeroB
      · apply extD hf.1.1 (zdeg 0 0)
        intro w hw
        rw [(c0 hw).1]
        exact h
      · simpa only [if_true] using hf.1.2
  · intro z
    have d : BarInDeg 0 0 (pt [] z) := ptdeg (by simp [IsComp, listSum, AllPos]) z
    refine ⟨(pt [] z,Z), ⟨⟨d, ?_⟩, (bottom d).2, ?_⟩, by simp [pt]⟩
    · exact fun _ => rfl
    · intro w
      simp only [evenBarDiff, dz]
      simp [pt]

lemma e0 (k : ℕ) (hk : 1 ≤ k) :
    HomologyIsoZMod evenBarAdd (EvenBarIsCycle 0 k) (EvenBarIsBoundary 0 k) 1 := by
  intro f hf
  have a := atZero hf.1.1 hk
  have b : BarInDeg 0 (k-1) f.2 := by simpa [show k ≠ 0 by omega] using hf.1.2
  by_cases he : k = 1
  · subst k
    let g : EvenBarChain := (pt [1] (-f.2 []),Z)
    have dg : EvenBarInDeg 1 1 g := ⟨basis1 1 le_rfl _, zdeg 1 0⟩
    have t := degE (k := 0) dg
    refine ⟨g,dg,fun w => (atZero t.1 le_rfl w).trans (a w).symm, ?_⟩
    apply extD (show BarInDeg 0 0 (evenBarDiff g).2 from t.2) b
    intro w hw
    rw [(c0 hw).1]
    simp [g, evenBarDiff, dz, altSign, pt]
  · exact ezeroB a (atZero b (by omega))

lemma e11 : HomologyIsoZMod evenBarAdd (EvenBarIsCycle 1 1) (EvenBarIsBoundary 1 1) 1 := by
  intro f hf
  apply ezeroB
  · apply extD hf.1.1 (zdeg 1 1)
    intro w hw
    rw [(c1 hw).1]
    have h := hf.2.2 []
    simp [evenBarDiff, dnil, altSign] at h
    exact h
  · exact van (show BarInDeg 1 0 f.2 from hf.1.2) (by decide)

lemma e1surj (k : ℕ) (hk : 1 ≤ k) (z : ℤ) :
    EvenBarIsCycle 1 (k+1) (pt [k+1] z, Z) := by
  have dg : EvenBarInDeg 1 (k+1) (pt [k+1] z, Z) := ⟨basis1 _ (by omega) _, by
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact zdeg _ _⟩
  have t := degE dg
  simp only [EvenBarInDeg, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at t
  exact ⟨dg, atZero t.1 (by omega), atZero t.2 hk⟩

lemma e1b {k : ℕ} {f : EvenBarChain} (hf : EvenBarInDeg 1 (k+1) f)
    (g : BarChain) (dg : BarInDeg 2 (k+1) g) (a : barDiff g [k+1] = f.1 [k+1])
    (b : g [k,1] = f.2 [k]) : EvenBarIsBoundary 1 (k+1) f := by
  have h : EvenBarInDeg 2 (k+1) (g,Z) := ⟨dg, by
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact zdeg _ _⟩
  have t := degE h
  refine ⟨(g,Z), h, extD t.1 hf.1 ?_, ?_⟩
  · intro w hw
    rw [(c1 hw).1]
    exact a
  · simp only [EvenBarInDeg, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at t hf
    apply extD t.2 hf.2
    intro w hw
    rw [(c1 hw).1]
    simp [evenBarDiff, dz, altSign, b]

lemma D2 (g : BarChain) : barDiff g [2] = -(2 * g [1,1]) := by
  simp [singleD,S]

lemma e12 : HomologyIsoZMod evenBarAdd (EvenBarIsCycle 1 2) (EvenBarIsBoundary 1 2) 0 := by
  refine iso (fun f => f.1 [2] + 2 * f.2 [1]) ?_ ?_ ?_
  · intro f g
    simp only [evenBarAdd,barAdd]
    ring
  · intro f hf
    simp only [Nat.cast_zero, zero_dvd_iff]
    constructor
    · rintro ⟨g,_,u,v⟩
      rw [← u, ← v]
      simp [evenBarDiff, singleD, S, altSign]
    · intro h
      apply e1b (k := 1) hf.1 (pt [1,1] (f.2 [1])) (ptdeg (by simp [IsComp,listSum,AllPos]) _)
      · rw [D2]
        simp only [pt, ↓reduceIte, Nat.reduceAdd]
        omega
      · simp [pt]
  · intro z
    exact ⟨_, e1surj 1 le_rfl z, by simp [pt,Z]⟩

lemma e1 (k : ℕ) (hk : 3 ≤ k) :
    HomologyIsoZMod evenBarAdd (EvenBarIsCycle 1 k) (EvenBarIsBoundary 1 k) (binomGcd k) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  refine iso (fun f => f.1 [l+1]) (fun _ _ => rfl) ?_
    (fun z => ⟨_, e1surj l (by omega) z, by simp [pt]⟩)
  intro f hf
  constructor
  · rintro ⟨g,_,hg,_⟩
    rw [← hg]
    exact divides g.1 _
  · intro h
    obtain ⟨g,d,a,b⟩ := adjust _ hk _ (f.2 [l]) h
    exact e1b hf.1 g d a b

lemma D3 (f : BarChain) : barDiff f [3] = -(3 * f [1,2] + 3 * f [2,1]) := by
  rw [singleD,S]
  norm_num [sum_range_succ, Nat.choose]

lemma D12 (f : BarChain) : barDiff f [1,2] = 2 * f [1,1,1] := by
  rw [dc, D2]
  simp [S,tailC]

lemma D21 (f : BarChain) : barDiff f [2,1] = -(2 * f [1,1,1]) := by
  rw [dc, singleD]
  simp [S]

lemma ext22 {f g : BarChain} (hf : BarInDeg 2 2 f) (hg : BarInDeg 2 2 g)
    (h : f [1,1] = g [1,1]) : ∀ w, f w = g w := by
  apply extD hf hg
  intro w hw
  obtain ⟨i,j,rfl,s,a,b⟩ := c2 hw
  rw [show i = 1 by omega, show j = 1 by omega]
  exact h

lemma ext23 {f g : BarChain} (hf : BarInDeg 2 3 f) (hg : BarInDeg 2 3 g)
    (h : f [1,2] = g [1,2]) (t : f [2,1] = g [2,1]) : ∀ w, f w = g w := by
  apply extD hf hg
  intro w hw
  obtain ⟨i,j,rfl,s,a,b⟩ := c2 hw
  by_cases e : i = 1
  · rw [e, show j = 2 by omega]
    exact h
  · rw [show i = 2 by omega, show j = 1 by omega]
    exact t

lemma vanish22 {f : BarChain} (h : BarIsCycle 2 2 f) : ∀ w, f w = 0 := by
  apply ext22 h.1 (zdeg 2 2)
  have e := h.2 [2]
  rw [D2] at e
  change f [1,1] = 0
  omega

lemma triple (z : ℤ) : BarInDeg 3 3 (pt [1,1,1] z) :=
  ptdeg (by simp [IsComp, listSum, AllPos]) _

lemma o23 : HomologyIsoZMod barAdd (BarIsCycle 2 3) (BarIsBoundary 2 3) 2 := by
  refine iso (fun f => f [1,2]) (fun _ _ => rfl) ?_ ?_
  · intro f hf
    constructor
    · rintro ⟨g,_,hg⟩
      rw [← hg,D12]
      exact ⟨g [1,1,1],rfl⟩
    · rintro ⟨q,hq⟩
      have h := hf.2 [3]
      rw [D3] at h
      norm_num at hq
      refine ⟨_,triple q,ext23 (degD (triple q)) hf.1 ?_ ?_⟩
      · rw [D12]
        simp [pt,hq]
      · rw [D21]
        simp only [pt,↓reduceIte]
        omega
  · intro z
    let f := pairC 3 (fun i => if i = 0 then z else -z)
    have d : BarInDeg 2 3 f := pairDeg _ _
    refine ⟨f,⟨d,extD (degD d) (zdeg 1 3) ?_⟩,by simp [f,pairC]⟩
    intro w hw
    rw [(c1 hw).1,D3]
    simp [f,pairC]

lemma e22 : HomologyIsoZMod evenBarAdd (EvenBarIsCycle 2 2) (EvenBarIsBoundary 2 2) 1 := by
  intro f hf
  exact ezeroB (vanish22 ⟨hf.1.1,hf.2.1⟩) (van (show BarInDeg 2 1 f.2 from hf.1.2) (by decide))

lemma e23 : HomologyIsoZMod evenBarAdd (EvenBarIsCycle 2 3) (EvenBarIsBoundary 2 3) 1 := by
  intro f hf
  have a := hf.2.1 [3]
  have b := hf.2.2 [2]
  simp only [evenBarDiff,D3] at a
  change barDiff f.2 [2] + 1 * f.1 [2,1] = 0 at b
  rw [D2] at b
  let g : EvenBarChain := (pt [1,1,1] (-f.2 [1,1]),Z)
  have d : EvenBarInDeg 3 3 g := ⟨triple _,zdeg 3 2⟩
  have t := degE (k := 2) d
  refine ⟨g,d,ext23 t.1 hf.1.1 ?_ ?_,
    ext22 (show BarInDeg 2 2 (evenBarDiff g).2 from t.2) hf.1.2 ?_⟩
  · simp only [g,evenBarDiff,D12,pt,↓reduceIte]
    omega
  · simp only [g,evenBarDiff,D21,pt,↓reduceIte]
    omega
  · simp [g,evenBarDiff,dz,altSign,pt]

end BarProof

open BarProof

theorem OMA.solution : type_of% @OMA.S_mo_326340.main := by
  refine ⟨⟨gamma, dd, fun c m w => ⟨rr c.1 m w, rr c.2 m w⟩,
      fun p c hc m w h => ⟨hom p c.1 hc.1 m w h, hom p c.2 hc.2 m w h⟩,
      fun c w => rz c.1 w⟩,
    ⟨o00, ?_, ?_, o1 1 le_rfl, fun k hk => o1 k (by omega), pp, mixed⟩,
    ⟨ee, e00, e0, e11, e12, e1⟩,
    ⟨?_, o23, e22, e23⟩, ?_, ?_⟩
  · intro k hk f hf
    exact zeroB (atZero hf.1 hk)
  · intro p k h f hf
    exact zeroB (van hf.1 h)
  · intro f hf
    exact zeroB (vanish22 hf)
  · intro d _
    constructor
    · intro f g h k
      simpa [polyMulShift] using h (k+d)
    · intro h
      constructor
      · intro hh
        refine ⟨fun i => h (i+d), fun k => ?_⟩
        unfold polyMulShift
        split
        · simp only [Nat.sub_add_cancel (show d ≤ k by omega)]
        · exact (hh k (by omega)).symm
      · rintro ⟨f,hf⟩ k hk
        rw [← hf]
        simp [polyMulShift,hk.not_ge]
  · intro n _
    refine ⟨by simp [rationalEMDim], by simp [rationalEMDim], ?_⟩
    intro r p q hr
    by_cases h : p < r
    · exact Or.inr (Or.inr h)
    · left
      simp [rationalEMDim, show p ≠ 0 by omega, show p ≠ 1 by omega]
