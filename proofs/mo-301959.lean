import OMAStatements.S_mo_301959

namespace OMA.S_mo_301959

/-! ### Part 0: Elementary Prime, Divisibility, and List Helpers -/

private lemma prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      rcases hp.2 (Nat.gcd p a) hd with h1 | hp'
      · exact h1
      · exfalso; apply ha; rw [← hp']; exact Nat.gcd_dvd_right p a
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop h)

private lemma prime_dvd_sq {p x : Nat} (hp : IsPrimeNat p) (h : p ∣ x * x) : p ∣ x := by
  rcases prime_dvd_mul hp h with h1 | h1 <;> exact h1

private lemma prime_pow_dvd_sq_iff {p : Nat} (hp : IsPrimeNat p) :
    ∀ (n x : Nat), p ^ n ∣ x * x ↔ p ^ ((n + 1) / 2) ∣ x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x
    match n with
    | 0 => simp
    | 1 =>
      simp only [Nat.pow_one, show (1 + 1) / 2 = 1 by decide]
      exact ⟨prime_dvd_sq hp, fun ⟨k, hk⟩ => ⟨k * x, by rw [hk, Nat.mul_assoc]⟩⟩
    | m + 2 =>
      have hp_pos : 0 < p := by have := hp.1; omega
      have hdiv_eq : (m + 2 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      rw [hdiv_eq]
      constructor
      · intro h
        have hp_dvd_x2 : p ∣ x * x := by
          apply Nat.dvd_trans _ h
          rw [Nat.pow_succ, Nat.pow_succ]
          exact ⟨p ^ m * p, by rw [Nat.mul_comm (p ^ m * p) p]⟩
        obtain ⟨y, hy⟩ := prime_dvd_sq hp hp_dvd_x2
        have hpm : p ^ m ∣ y * y := by
          obtain ⟨q, hq⟩ := h
          have h1 : p * p * (y * y) = p * p * (p ^ m * q) := by
            calc p * p * (y * y) = (p * y) * (p * y) := by
                  rw [Nat.mul_assoc, ← Nat.mul_assoc p y, Nat.mul_comm p y, Nat.mul_assoc y, ← Nat.mul_assoc,
                    Nat.mul_comm y p]
              _ = x * x := by rw [hy]
              _ = p ^ (m + 2) * q := hq
              _ = p * p * (p ^ m * q) := by
                  rw [Nat.pow_add, Nat.pow_two, Nat.mul_comm (p ^ m), Nat.mul_assoc]
          have h2 : y * y = p ^ m * q := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp_pos hp_pos) h1
          exact ⟨q, h2⟩
        obtain ⟨z, hz⟩ := (ih m (by omega) y).mp hpm
        refine ⟨z, ?_⟩
        rw [hy, hz, Nat.pow_succ, Nat.mul_comm (p ^ ((m + 1) / 2)) p, Nat.mul_assoc]
      · rintro ⟨z, hz⟩
        have h1 : x * x = p ^ (2 * ((m + 1) / 2 + 1)) * (z * z) := by
          have hsq : ∀ a b : Nat, (a * b) * (a * b) = (a * a) * (b * b) := fun a b => by
            rw [Nat.mul_assoc, ← Nat.mul_assoc b a, Nat.mul_comm b a, Nat.mul_assoc a, ← Nat.mul_assoc]
          rw [hz, hsq, ← Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm _ 2]
        have hle : m + 2 ≤ 2 * ((m + 1) / 2 + 1) := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [h1, hd, Nat.pow_add p (m + 2) d, Nat.mul_assoc]
        exact ⟨p ^ d * (z * z), rfl⟩

private lemma list_range_mul (a b : Nat) :
    List.range (a * b) = (List.range a).flatMap (fun q => (List.range b).map (fun r => q * b + r)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton]

private lemma list_filter_length_flatMap {α β : Type} (l : List α) (f : α → List β) (P : β → Bool) :
    ((l.flatMap f).filter P).length = (l.map (fun a => ((f a).filter P).length)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ih]

private lemma list_length_flatMap {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private lemma list_sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]

private lemma list_sum_congr {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a = g a) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private lemma list_sum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    (la.map (fun a => (lb.map (fun b => f a b)).sum)).sum =
      (lb.map (fun b => (la.map (fun a => f a b)).sum)).sum := by
  induction la with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have : (lb.map (fun _ => 0)).sum = 0 := by rw [list_sum_map_const, Nat.mul_zero]
    exact this.symm
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction lb with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.map_cons, List.sum_cons]
      omega

private lemma list_sum_flatMap {α : Type} (l : List α) (f : α → List Nat) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private lemma exists_bezout : ∀ a b : Nat,
    ∃ x y : Int, Int.ofNat (Nat.gcd a b) = Int.ofNat a * x + Int.ofNat b * y := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    cases a with
    | zero => exact ⟨0, 1, by simp⟩
    | succ a' =>
      have hlt : b % (a' + 1) < a' + 1 := Nat.mod_lt b (Nat.succ_pos a')
      obtain ⟨x, y, hxy⟩ := ih (b % (a' + 1)) hlt (a' + 1)
      refine ⟨y - Int.ofNat (b / (a' + 1)) * x, x, ?_⟩
      rw [Nat.gcd_rec, hxy]
      have hdiv : Int.ofNat b = Int.ofNat (a' + 1) * Int.ofNat (b / (a' + 1)) + Int.ofNat (b % (a' + 1)) := by
        have := Nat.div_add_mod b (a' + 1)
        exact (congrArg Int.ofNat this).symm
      have h1 : Int.ofNat (b % (a' + 1)) * x = Int.ofNat b * x - Int.ofNat (a' + 1) * Int.ofNat (b / (a' + 1)) * x := by
        have h2 := congrArg (· * x) hdiv
        rw [Int.add_mul] at h2; omega
      rw [Int.mul_sub, ← Int.mul_assoc]
      omega

private lemma list_filter_length_map {α β : Type} (l : List α) (f : α → β) (P : β → Bool) :
    ((l.map f).filter P).length = (l.filter (fun a => P (f a))).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.filter_cons]
    cases P (f a) <;> simp [ih]

private lemma list_filter_congr_length {α : Type} (l : List α) (P Q : α → Bool)
    (h : ∀ a ∈ l, P a = Q a) : (l.filter P).length = (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, h a (List.mem_cons_self ..)]
    cases Q a <;> simp [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private lemma count_multiples_range (a b : Nat) (hb : 0 < b) :
    ((List.range (a * b)).filter (fun x => decide (b ∣ x))).length = a := by
  rw [list_range_mul, list_filter_length_flatMap]
  have h1 : ∀ q ∈ List.range a, (((List.range b).map (fun r => q * b + r)).filter (fun x => decide (b ∣ x))).length = 1 := by
    intro q _
    rw [list_filter_length_map]
    have h2 : ((List.range b).filter (fun r => decide (b ∣ q * b + r))).length =
        ((List.range b).filter (fun r => decide (r = 0))).length := by
      apply list_filter_congr_length
      intro r hr
      have hrb : r < b := List.mem_range.mp hr
      simp only [decide_eq_decide]
      constructor
      · intro hdvd
        have hr_dvd : b ∣ r := (Nat.dvd_add_right ⟨q, Nat.mul_comm q b⟩).mp hdvd
        exact Nat.eq_zero_of_dvd_of_lt hr_dvd hrb
      · intro hr0; subst hr0; exact ⟨q, by rw [Nat.add_zero, Nat.mul_comm]⟩
    rw [h2]
    cases b with
    | zero => omega
    | succ b' =>
      rw [List.range_succ_eq_map, List.filter_cons]
      simp only [decide_true, ite_true, List.length_cons]
      have hnil : ((List.range b').map Nat.succ |>.filter (fun r => decide (r = 0))).length = 0 := by
        rw [list_filter_length_map]
        have : ∀ x ∈ List.range b', decide (x.succ = 0) = false := fun x _ => by
          rw [decide_eq_false_iff_not]; omega
        rw [list_filter_congr_length _ _ (fun _ => false) this]
        simp
      rw [hnil]
  rw [list_sum_congr _ _ (fun _ => 1) h1, list_sum_map_const, List.length_range, Nat.mul_one]

/-! ### Part 1 & Part 2 Proofs -/

private lemma part1 (p n : Nat) (hp : IsPrimeNat p) (hn : 2 ≤ n) :
    sameSpecialFiber p polyX2 (polyX2SubP p) ∧
    uniPointCount polyX2 (p ^ n) = p ^ (n / 2) ∧
    uniPointCount (polyX2SubP p) (p ^ n) = 0 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold sameSpecialFiber modUniPoly polyX2 polyX2SubP
    simp only [List.map_cons, List.map_nil]
    have hneg : (-Int.ofNat p) % Int.ofNat p = 0 :=
      Int.emod_eq_zero_of_dvd ⟨-1, by rw [Int.mul_neg, Int.mul_one]⟩
    have hzero : (0 : Int) % Int.ofNat p = 0 := Int.zero_emod _
    rw [hneg, hzero]
  · unfold uniPointCount polyX2
    have hpred : ∀ x ∈ List.range (p ^ n),
        decide (evalUni [0, 0, 1] (Int.ofNat x) % Int.ofNat (p ^ n) = 0) =
          decide (p ^ ((n + 1) / 2) ∣ x) := by
      intro x _
      simp only [evalUni, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one, decide_eq_decide]
      have heq : Int.ofNat x * Int.ofNat x % Int.ofNat (p ^ n) = Int.ofNat (x * x % p ^ n) := rfl
      rw [heq]
      constructor
      · intro h
        have hmod : x * x % p ^ n = 0 := Int.ofNat.inj h
        exact (prime_pow_dvd_sq_iff hp n x).mp (Nat.dvd_of_mod_eq_zero hmod)
      · intro h
        have hdvd : p ^ n ∣ x * x := (prime_pow_dvd_sq_iff hp n x).mpr h
        rw [Nat.mod_eq_zero_of_dvd hdvd]; rfl
    rw [list_filter_congr_length _ _ _ hpred]
    have hpow : p ^ n = p ^ (n / 2) * p ^ ((n + 1) / 2) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]
    exact count_multiples_range (p ^ (n / 2)) (p ^ ((n + 1) / 2)) (Nat.pow_pos hp_pos)
  · unfold uniPointCount polyX2SubP
    have hpred : ∀ x ∈ List.range (p ^ n),
        decide (evalUni [-Int.ofNat p, 0, 1] (Int.ofNat x) % Int.ofNat (p ^ n) = 0) = false := by
      intro x _
      rw [decide_eq_false_iff_not]
      intro h
      simp only [evalUni, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] at h
      have h2 : (p * p : Nat) ∣ p ^ n := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
        rw [hd, Nat.pow_add, Nat.pow_two]
        exact ⟨p ^ d, rfl⟩
      have hdiv_pn : Int.ofNat (p ^ n) ∣ -Int.ofNat p + Int.ofNat x * Int.ofNat x :=
        Int.dvd_of_emod_eq_zero h
      have hdiv_p2 : Int.ofNat (p * p) ∣ -Int.ofNat p + Int.ofNat x * Int.ofNat x :=
        Int.dvd_trans (Int.ofNat_dvd.mpr h2) hdiv_pn
      have hdiv_p : Int.ofNat p ∣ -Int.ofNat p + Int.ofNat x * Int.ofNat x :=
        Int.dvd_trans ⟨Int.ofNat p, rfl⟩ hdiv_p2
      have hdiv_x2 : Int.ofNat p ∣ Int.ofNat (x * x) := by
        obtain ⟨q, hq⟩ := hdiv_p
        refine ⟨q + 1, ?_⟩
        change Int.ofNat x * Int.ofNat x = Int.ofNat p * (q + 1)
        rw [Int.mul_add, Int.mul_one, ← hq]
        omega
      have hpx : p ∣ x := prime_dvd_sq hp (Int.ofNat_dvd.mp hdiv_x2)
      obtain ⟨k, hk⟩ := hpx
      have hp2_x2 : Int.ofNat (p * p) ∣ Int.ofNat x * Int.ofNat x := by
        refine ⟨Int.ofNat (k * k), ?_⟩
        have hnat : x * x = p * p * (k * k) := by
          rw [hk, Nat.mul_assoc, ← Nat.mul_assoc k p, Nat.mul_comm k p, Nat.mul_assoc p, ← Nat.mul_assoc]
        exact congrArg Int.ofNat hnat
      have hp2_p : Int.ofNat (p * p) ∣ Int.ofNat p := by
        obtain ⟨q1, hq1⟩ := hdiv_p2
        obtain ⟨q2, hq2⟩ := hp2_x2
        refine ⟨q2 - q1, ?_⟩
        rw [Int.mul_sub, ← hq1, ← hq2]; omega
      have hnat_dvd : p * p ∣ p := Int.ofNat_dvd.mp hp2_p
      have hle : p * p ≤ p := Nat.le_of_dvd hp_pos hnat_dvd
      have hgt : p < p * p := by
        have hp2 : 2 ≤ p := hp.1
        calc p = p * 1 := (Nat.mul_one p).symm
          _ < p * p := Nat.mul_lt_mul_of_pos_left (by omega) hp_pos
      omega
    rw [list_filter_congr_length _ _ (fun _ => false) hpred]
    simp

private lemma part2 (p n : Nat) (hp : IsPrimeNat p) (hn : 2 ≤ n)
    (L : UniPoly → Int) (hinv : ∀ f g : UniPoly, sameSpecialFiber p f g → L f = L g) :
    ¬ (∀ f : UniPoly, L f = Int.ofNat (uniPointCount f (p ^ n))) := by
  intro hall
  obtain ⟨hsame, hc1, hc2⟩ := part1 p n hp hn
  have heq : Int.ofNat (uniPointCount polyX2 (p ^ n)) = Int.ofNat (uniPointCount (polyX2SubP p) (p ^ n)) := by
    rw [← hall polyX2, ← hall (polyX2SubP p)]
    exact hinv polyX2 (polyX2SubP p) hsame
  rw [hc1, hc2] at heq
  have h0 : p ^ (n / 2) = 0 := Int.ofNat.inj heq
  have hpos : 0 < p ^ (n / 2) := Nat.pow_pos (by have := hp.1; omega)
  omega

/-! ### Part 3: Witt-2 Taylor Congruence and Greenberg Realization -/

private lemma evalUni_derivUniAux_succ (k : Nat) (cs : UniPoly) (x : Int) :
    evalUni (derivUniAux (k + 1) cs) x = evalUni (derivUniAux k cs) x + evalUni cs x := by
  induction cs generalizing k with
  | nil => simp [derivUniAux, evalUni]
  | cons c cs ih =>
    simp only [derivUniAux, evalUni, ih]
    have h1 : Int.ofNat (k + 1) * c = Int.ofNat k * c + c := by
      have : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
      rw [this, Int.add_mul, Int.one_mul]
    rw [h1, Int.mul_add]
    omega

private lemma evalUni_derivUni_cons (c : Int) (cs : UniPoly) (x : Int) :
    evalUni (derivUni (c :: cs)) x = evalUni cs x + x * evalUni (derivUni cs) x := by
  cases cs with
  | nil => simp [derivUni, derivUniAux, evalUni]
  | cons c1 cs1 =>
    simp only [derivUni, derivUniAux, evalUni]
    have h1 : Int.ofNat 1 * c1 = c1 := Int.one_mul c1
    rw [h1, evalUni_derivUniAux_succ 1 cs1 x, Int.mul_add]
    omega

private lemma taylor_uni (p : Nat) (f : UniPoly) (x0 x1 : Int) :
    evalUni f (x0 + Int.ofNat p * x1) % Int.ofNat (p * p) =
      (evalUni f x0 + Int.ofNat p * (evalUni (derivUni f) x0 * x1)) % Int.ofNat (p * p) := by
  induction f with
  | nil => simp [evalUni, derivUni]
  | cons c cs ih =>
    have hmod_dvd : ∀ a b : Int, Int.ofNat (p * p) ∣ (a - b) → a % Int.ofNat (p * p) = b % Int.ofNat (p * p) := by
      intro a b ⟨q, hq⟩
      have ha : a = b + Int.ofNat (p * p) * q := by omega
      rw [ha, Int.add_mul_emod_self_left]
    have hcs_dvd : Int.ofNat (p * p) ∣ (evalUni cs (x0 + Int.ofNat p * x1) -
        (evalUni cs x0 + Int.ofNat p * (evalUni (derivUni cs) x0 * x1))) :=
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ih, Int.sub_self, Int.zero_emod])
    obtain ⟨q, hq⟩ := hcs_dvd
    have hcs_eq : evalUni cs (x0 + Int.ofNat p * x1) =
        evalUni cs x0 + Int.ofNat p * (evalUni (derivUni cs) x0 * x1) + Int.ofNat (p * p) * q := by
      omega
    apply hmod_dvd
    simp only [evalUni, evalUni_derivUni_cons, hcs_eq]
    have hpp : Int.ofNat (p * p) = Int.ofNat p * Int.ofNat p := rfl
    refine ⟨(x0 + Int.ofNat p * x1) * q + evalUni (derivUni cs) x0 * x1 * x1, ?_⟩
    rw [hpp]
    simp only [Int.mul_add, Int.add_mul]
    have h1 : Int.ofNat p * x1 * (Int.ofNat p * (evalUni (derivUni cs) x0 * x1)) =
        Int.ofNat p * Int.ofNat p * (evalUni (derivUni cs) x0 * x1 * x1) := by
      rw [Int.mul_assoc (Int.ofNat p) x1, Int.mul_comm x1 (Int.ofNat p * _),
        ← Int.mul_assoc (Int.ofNat p), ← Int.mul_assoc (Int.ofNat p),
        Int.mul_assoc (Int.ofNat p * Int.ofNat p)]
    have h2 : Int.ofNat p * (x0 * evalUni (derivUni cs) x0 * x1) =
        x0 * (Int.ofNat p * (evalUni (derivUni cs) x0 * x1)) := by
      rw [Int.mul_assoc x0, ← Int.mul_assoc (Int.ofNat p) x0, Int.mul_comm (Int.ofNat p) x0, Int.mul_assoc]
    have h3 : Int.ofNat p * (evalUni cs x0 * x1) = Int.ofNat p * x1 * evalUni cs x0 := by
      rw [Int.mul_assoc, Int.mul_comm (evalUni cs x0) x1, ← Int.mul_assoc]
    have h4 : x0 * (Int.ofNat p * Int.ofNat p * q) + Int.ofNat p * x1 * (Int.ofNat p * Int.ofNat p * q) =
        Int.ofNat p * Int.ofNat p * (x0 * q) + Int.ofNat p * Int.ofNat p * (Int.ofNat p * x1 * q) := by
      congr 1
      · rw [← Int.mul_assoc, Int.mul_comm x0 (Int.ofNat p * Int.ofNat p), Int.mul_assoc]
      · rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat p * x1) (Int.ofNat p * Int.ofNat p), Int.mul_assoc]
    omega

private lemma mod_p2_iff_greenberg (p : Nat) (hp : 1 ≤ p) (v dv x1 : Int) :
    (v + Int.ofNat p * (dv * x1)) % Int.ofNat (p * p) = 0 ↔
      v % Int.ofNat p = 0 ∧ (v / Int.ofNat p + dv * x1) % Int.ofNat p = 0 := by
  have hp0 : Int.ofNat p ≠ 0 := by change (p : Int) ≠ 0; omega
  have hpp : Int.ofNat (p * p) = Int.ofNat p * Int.ofNat p := rfl
  constructor
  · intro h
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h
    rw [hpp] at hq
    have hv_dvd : Int.ofNat p ∣ v := ⟨Int.ofNat p * q - dv * x1, by rw [Int.mul_sub, ← Int.mul_assoc]; omega⟩
    have hv_mod : v % Int.ofNat p = 0 := Int.emod_eq_zero_of_dvd hv_dvd
    refine ⟨hv_mod, ?_⟩
    have hv_eq : v = Int.ofNat p * (v / Int.ofNat p) := by
      have := Int.ediv_mul_add_emod v (Int.ofNat p)
      rw [Int.mul_comm] at this
      omega
    have h2 : Int.ofNat p * (v / Int.ofNat p + dv * x1) = Int.ofNat p * (Int.ofNat p * q) := by
      rw [Int.mul_add, ← hv_eq, hq, Int.mul_assoc]
    have h3 : v / Int.ofNat p + dv * x1 = Int.ofNat p * q := Int.eq_of_mul_eq_mul_left hp0 h2
    exact Int.emod_eq_zero_of_dvd ⟨q, h3⟩
  · rintro ⟨hv_mod, h2⟩
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h2
    have hv_eq : v = Int.ofNat p * (v / Int.ofNat p) := by
      have := Int.ediv_mul_add_emod v (Int.ofNat p)
      rw [Int.mul_comm] at this
      omega
    apply Int.emod_eq_zero_of_dvd
    refine ⟨q, ?_⟩
    rw [hpp, Int.mul_assoc, ← hq, Int.mul_add, ← hv_eq]

private lemma part3 (p : Nat) (f : UniPoly) (hp : 1 ≤ p) :
    (∀ x0 x1 : Int,
      evalUni f (x0 + Int.ofNat p * x1) % Int.ofNat (p * p) =
        (evalUni f x0 + Int.ofNat p * (evalUni (derivUni f) x0 * x1)) % Int.ofNat (p * p)) ∧
    uniPointCount f (p ^ 2) = greenberg2UniCount f p := by
  refine ⟨taylor_uni p f, ?_⟩
  unfold uniPointCount greenberg2UniCount
  rw [Nat.pow_two, list_range_mul p p, list_filter_length_flatMap, list_length_flatMap]
  have h1 : ((List.range p).map (fun x1 =>
      (((List.range p).map (fun x0 => x1 * p + x0)).filter
        (fun x => decide (evalUni f (Int.ofNat x) % Int.ofNat (p * p) = 0))).length)).sum =
      ((List.range p).map (fun x1 =>
        ((List.range p).map (fun x0 =>
          if decide (evalUni f (Int.ofNat (x1 * p + x0)) % Int.ofNat (p * p) = 0) then 1 else 0)).sum)).sum := by
    apply list_sum_congr
    intro x1 _
    rw [list_filter_length_map]
    have hlen : ∀ (l : List Nat) (P : Nat → Bool),
        (l.filter P).length = (l.map (fun a => if P a then 1 else 0)).sum := by
      intro l P
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases P a <;> simp [ih]; omega
    exact hlen _ _
  rw [h1, list_sum_swap]
  apply list_sum_congr
  intro x0 _
  have hlen : ∀ (l : List Nat) (P : Nat → Bool),
      (l.filter P).length = (l.map (fun a => if P a then 1 else 0)).sum := by
    intro l P
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases P a <;> simp [ih]; omega
  rw [hlen]
  apply list_sum_congr
  intro x1 _
  have harg : Int.ofNat (x1 * p + x0) = Int.ofNat x0 + Int.ofNat p * Int.ofNat x1 := by
    change Int.ofNat x1 * Int.ofNat p + Int.ofNat x0 = _
    rw [Int.add_comm, Int.mul_comm]
  rw [harg, taylor_uni p f (Int.ofNat x0) (Int.ofNat x1)]
  have hiff := mod_p2_iff_greenberg p hp (evalUni f (Int.ofNat x0)) (evalUni (derivUni f) (Int.ofNat x0)) (Int.ofNat x1)
  have hdec : decide ((evalUni f (Int.ofNat x0) + Int.ofNat p * (evalUni (derivUni f) (Int.ofNat x0) * Int.ofNat x1)) % Int.ofNat (p * p) = 0) =
      decide (evalUni f (Int.ofNat x0) % Int.ofNat p = 0 ∧
        (evalUni f (Int.ofNat x0) / Int.ofNat p + evalUni (derivUni f) (Int.ofNat x0) * Int.ofNat x1) % Int.ofNat p = 0) :=
    decide_eq_decide.mpr hiff
  rw [hdec]

/-! ### Part 4: Smooth Hensel Lifting (1D and 2D) -/

private lemma linear_congr_unique_count (p : Nat) (hp : IsPrimeNat p) (b a : Int)
    (ha : a % Int.ofNat p ≠ 0) :
    ((List.range p).filter (fun x => decide ((b + a * Int.ofNat x) % Int.ofNat p = 0))).length = 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have ha_nonneg : 0 ≤ a % Int.ofNat p := Int.emod_nonneg a (by change (p : Int) ≠ 0; omega)
  have ha_lt_int : a % Int.ofNat p < Int.ofNat p := Int.emod_lt_of_pos a (by change (0 : Int) < (p : Int); omega)
  have hlt : (a % Int.ofNat p).toNat < p := by
    have : ((a % Int.ofNat p).toNat : Int) < (p : Int) := by
      rw [Int.toNat_of_nonneg ha_nonneg]; exact ha_lt_int
    omega
  have hpos : 0 < (a % Int.ofNat p).toNat := by omega
  have hcop : Nat.gcd (a % Int.ofNat p).toNat p = 1 := by
    rcases hp.2 (Nat.gcd (a % Int.ofNat p).toNat p) (Nat.gcd_dvd_right _ _) with h1 | hp'
    · exact h1
    · exfalso
      have hdvd : p ∣ (a % Int.ofNat p).toNat := by
        have h := Nat.gcd_dvd_left (a % Int.ofNat p).toNat p
        rwa [hp'] at h
      have hle : p ≤ (a % Int.ofNat p).toNat := Nat.le_of_dvd hpos hdvd
      omega
  obtain ⟨u, v, hbez⟩ := exists_bezout (a % Int.ofNat p).toNat p
  rw [hcop] at hbez
  have ha_nat : Int.ofNat (a % Int.ofNat p).toNat = a % Int.ofNat p := Int.toNat_of_nonneg ha_nonneg
  have hu : (a * u) % Int.ofNat p = 1 := by
    have h1 : (a % Int.ofNat p) * u = 1 - Int.ofNat p * v := by
      change (1 : Int) = Int.ofNat (a % Int.ofNat p).toNat * u + Int.ofNat p * v at hbez
      rw [ha_nat] at hbez
      omega
    have h2 : (a * u) % Int.ofNat p = ((a % Int.ofNat p) * u) % Int.ofNat p := by
      rw [Int.mul_emod (a % Int.ofNat p) u, Int.emod_emod, ← Int.mul_emod]
    rw [h2, h1]
    have h3 : (1 - Int.ofNat p * v) % Int.ofNat p = 1 % Int.ofNat p := by
      have : 1 - Int.ofNat p * v = 1 + Int.ofNat p * (-v) := by rw [Int.mul_neg]; omega
      rw [this, Int.add_mul_emod_self_left]
    rw [h3]
    have hp2 : 2 ≤ p := hp.1
    exact Int.emod_eq_of_lt (by decide) (by change (1 : Int) < (p : Int); omega)
  let xstar : Nat := ((-b * u) % Int.ofNat p).toNat
  have hxstar_nonneg : 0 ≤ (-b * u) % Int.ofNat p := Int.emod_nonneg _ (by change (p : Int) ≠ 0; omega)
  have hxstar_lt_int : (-b * u) % Int.ofNat p < Int.ofNat p := Int.emod_lt_of_pos _ (by change (0 : Int) < (p : Int); omega)
  have hxstar_eq : Int.ofNat xstar = (-b * u) % Int.ofNat p := Int.toNat_of_nonneg hxstar_nonneg
  have hxstar_lt : xstar < p := by
    have : (xstar : Int) < (p : Int) := by change Int.ofNat xstar < Int.ofNat p; rw [hxstar_eq]; exact hxstar_lt_int
    omega
  have hiff : ∀ x ∈ List.range p,
      decide ((b + a * Int.ofNat x) % Int.ofNat p = 0) = decide (x = xstar) := by
    intro x hx
    have hxp : x < p := List.mem_range.mp hx
    simp only [decide_eq_decide]
    constructor
    · intro h
      have h1 : (u * (b + a * Int.ofNat x)) % Int.ofNat p = 0 := by
        rw [Int.mul_emod, h, Int.mul_zero, Int.zero_emod]
      have h2 : (u * b + (a * u) * Int.ofNat x) % Int.ofNat p = 0 := by
        have heq : u * (b + a * Int.ofNat x) = u * b + (a * u) * Int.ofNat x := by
          rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm u a]
        rw [← heq]; exact h1
      have h3 : (u * b + Int.ofNat x) % Int.ofNat p = 0 := by
        rw [Int.add_emod, Int.mul_emod (a * u), hu, Int.one_mul, Int.emod_emod, ← Int.add_emod] at h2
        exact h2
      have h4 : Int.ofNat x % Int.ofNat p = (-b * u) % Int.ofNat p := by
        have hd : Int.ofNat p ∣ (Int.ofNat x - (-b * u)) := by
          obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h3
          refine ⟨q, ?_⟩
          have : -b * u = -(u * b) := by rw [Int.neg_mul, Int.mul_comm]
          omega
        obtain ⟨q, hq⟩ := hd
        have heq : Int.ofNat x = (-b * u) + Int.ofNat p * q := by omega
        rw [heq, Int.add_mul_emod_self_left]
      have h5 : Int.ofNat x % Int.ofNat p = Int.ofNat x :=
        Int.emod_eq_of_lt (by change (0 : Int) ≤ (x : Int); omega) (by change (x : Int) < (p : Int); omega)
      rw [h5, ← hxstar_eq] at h4
      exact Int.ofNat.inj h4
    · intro h
      subst h
      rw [hxstar_eq]
      have h1 : (b + a * ((-b * u) % Int.ofNat p)) % Int.ofNat p = (b + a * (-b * u)) % Int.ofNat p := by
        rw [Int.add_emod, Int.mul_emod a, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
      rw [h1]
      have h2 : b + a * (-b * u) = b * (1 - a * u) := by
        rw [Int.mul_sub, Int.mul_one, Int.neg_mul, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]
        omega
      have h1mod : (1 : Int) % Int.ofNat p = 1 :=
        Int.emod_eq_of_lt (by decide) (by have := hp.1; change (1 : Int) < (p : Int); omega)
      rw [h2, Int.mul_emod, Int.sub_emod, hu, h1mod, Int.sub_self, Int.zero_emod, Int.mul_zero, Int.zero_emod]
  rw [list_filter_congr_length _ _ _ hiff]
  have hcount : ∀ n k, k < n → ((List.range n).filter (fun x => decide (x = k))).length = 1 := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
      by_cases hkn : k = n
      · subst hkn
        simp only [decide_true, List.length_cons, List.length_nil]
        have hzero : ∀ x ∈ List.range k, decide (x = k) = false := fun x hx => by
          have := List.mem_range.mp hx; rw [decide_eq_false_iff_not]; omega
        rw [list_filter_congr_length _ _ (fun _ => false) hzero]
        simp
      · have hklt : k < n := by omega
        have hne : decide (n = k) = false := by rw [decide_eq_false_iff_not]; omega
        rw [hne, ih k hklt]
        simp
  exact hcount p xstar hxstar_lt

private lemma evalBi_derivBiX_cons (g : UniPoly) (gs : BiPoly) (x y : Int) :
    evalBi (derivBiX (g :: gs)) x y = evalUni (derivUni g) x + y * evalBi (derivBiX gs) x y := rfl

private lemma evalUni_map_mul (k : Nat) (g : UniPoly) (x : Int) :
    evalUni (g.map (fun c => Int.ofNat k * c)) x = Int.ofNat k * evalUni g x := by
  induction g with
  | nil => simp [evalUni]
  | cons c cs ih =>
    simp only [List.map_cons, evalUni, ih, Int.mul_add]
    congr 1
    rw [← Int.mul_assoc, Int.mul_comm x (Int.ofNat k), Int.mul_assoc]

private lemma evalBi_derivBiYAux_succ (k : Nat) (gs : BiPoly) (x y : Int) :
    evalBi (derivBiYAux (k + 1) gs) x y = evalBi (derivBiYAux k gs) x y + evalBi gs x y := by
  induction gs generalizing k with
  | nil => simp [derivBiYAux, evalBi]
  | cons g gs ih =>
    simp only [derivBiYAux, evalBi, evalUni_map_mul, ih]
    have h1 : Int.ofNat (k + 1) * evalUni g x = Int.ofNat k * evalUni g x + evalUni g x := by
      have : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
      rw [this, Int.add_mul, Int.one_mul]
    rw [h1, Int.mul_add]
    omega

private lemma evalBi_derivBiY_cons (g : UniPoly) (gs : BiPoly) (x y : Int) :
    evalBi (derivBiY (g :: gs)) x y = evalBi gs x y + y * evalBi (derivBiY gs) x y := by
  cases gs with
  | nil => simp [derivBiY, derivBiYAux, evalBi]
  | cons g1 gs1 =>
    simp only [derivBiY, derivBiYAux, evalBi, evalUni_map_mul]
    have h1 : Int.ofNat 1 * evalUni g1 x = evalUni g1 x := Int.one_mul _
    rw [h1, evalBi_derivBiYAux_succ 1 gs1 x y, Int.mul_add]
    omega

private lemma taylor_bi (p : Nat) (F : BiPoly) (x0 x1 y0 y1 : Int) :
    evalBi F (x0 + Int.ofNat p * x1) (y0 + Int.ofNat p * y1) % Int.ofNat (p * p) =
      (evalBi F x0 y0 + Int.ofNat p *
        (evalBi (derivBiX F) x0 y0 * x1 + evalBi (derivBiY F) x0 y0 * y1)) % Int.ofNat (p * p) := by
  induction F with
  | nil => simp [evalBi, derivBiX, derivBiY]
  | cons g gs ih =>
    have hmod_dvd : ∀ a b : Int, Int.ofNat (p * p) ∣ (a - b) → a % Int.ofNat (p * p) = b % Int.ofNat (p * p) := by
      intro a b ⟨q, hq⟩
      have ha : a = b + Int.ofNat (p * p) * q := by omega
      rw [ha, Int.add_mul_emod_self_left]
    have hqg_dvd : Int.ofNat (p * p) ∣ (evalUni g (x0 + Int.ofNat p * x1) -
        (evalUni g x0 + Int.ofNat p * (evalUni (derivUni g) x0 * x1))) :=
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, taylor_uni p g x0 x1, Int.sub_self, Int.zero_emod])
    have hqgs_dvd : Int.ofNat (p * p) ∣ (evalBi gs (x0 + Int.ofNat p * x1) (y0 + Int.ofNat p * y1) -
        (evalBi gs x0 y0 + Int.ofNat p * (evalBi (derivBiX gs) x0 y0 * x1 + evalBi (derivBiY gs) x0 y0 * y1))) :=
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ih, Int.sub_self, Int.zero_emod])
    obtain ⟨qg, hqg⟩ := hqg_dvd
    obtain ⟨qgs, hqgs⟩ := hqgs_dvd
    have hg_eq : evalUni g (x0 + Int.ofNat p * x1) =
        evalUni g x0 + Int.ofNat p * (evalUni (derivUni g) x0 * x1) + Int.ofNat (p * p) * qg := by omega
    have hgs_eq : evalBi gs (x0 + Int.ofNat p * x1) (y0 + Int.ofNat p * y1) =
        evalBi gs x0 y0 + Int.ofNat p * (evalBi (derivBiX gs) x0 y0 * x1 + evalBi (derivBiY gs) x0 y0 * y1) +
        Int.ofNat (p * p) * qgs := by omega
    apply hmod_dvd
    simp only [evalBi, evalBi_derivBiX_cons, evalBi_derivBiY_cons, hg_eq, hgs_eq]
    have hpp : Int.ofNat (p * p) = Int.ofNat p * Int.ofNat p := rfl
    let dx := evalBi (derivBiX gs) x0 y0 * x1 + evalBi (derivBiY gs) x0 y0 * y1
    refine ⟨qg + (y0 + Int.ofNat p * y1) * qgs + dx * y1, ?_⟩
    rw [hpp]
    simp only [Int.mul_add, Int.add_mul]
    have h1 : Int.ofNat p * y1 * (Int.ofNat p * dx) = Int.ofNat p * Int.ofNat p * (dx * y1) := by
      rw [Int.mul_assoc (Int.ofNat p) y1, Int.mul_comm y1 (Int.ofNat p * dx),
        ← Int.mul_assoc (Int.ofNat p), ← Int.mul_assoc (Int.ofNat p), Int.mul_assoc (Int.ofNat p * Int.ofNat p) dx y1]
    have hdx : Int.ofNat p * y1 * (Int.ofNat p * (evalBi (derivBiX gs) x0 y0 * x1)) +
        Int.ofNat p * y1 * (Int.ofNat p * (evalBi (derivBiY gs) x0 y0 * y1)) =
        Int.ofNat p * Int.ofNat p * (dx * y1) := by
      rw [← Int.mul_add, ← Int.mul_add]
      exact h1
    have h2 : y0 * (Int.ofNat p * (evalBi (derivBiX gs) x0 y0 * x1)) =
        Int.ofNat p * (y0 * evalBi (derivBiX gs) x0 y0 * x1) := by
      rw [← Int.mul_assoc, Int.mul_comm y0 (Int.ofNat p), Int.mul_assoc, Int.mul_assoc]
    have h3 : y0 * (Int.ofNat p * (evalBi (derivBiY gs) x0 y0 * y1)) =
        Int.ofNat p * (y0 * evalBi (derivBiY gs) x0 y0 * y1) := by
      rw [← Int.mul_assoc, Int.mul_comm y0 (Int.ofNat p), Int.mul_assoc, Int.mul_assoc]
    have h4 : Int.ofNat p * y1 * evalBi gs x0 y0 = Int.ofNat p * (evalBi gs x0 y0 * y1) := by
      rw [Int.mul_assoc, Int.mul_comm y1]
    have h5 : y0 * (Int.ofNat p * Int.ofNat p * qgs) + Int.ofNat p * y1 * (Int.ofNat p * Int.ofNat p * qgs) =
        Int.ofNat p * Int.ofNat p * (y0 * qgs) + Int.ofNat p * Int.ofNat p * (Int.ofNat p * y1 * qgs) := by
      congr 1
      · rw [← Int.mul_assoc, Int.mul_comm y0 (Int.ofNat p * Int.ofNat p), Int.mul_assoc]
      · rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat p * y1) (Int.ofNat p * Int.ofNat p), Int.mul_assoc]
    omega

private lemma part4 (p : Nat) (hp : IsPrimeNat p) :
    (∀ f : UniPoly, isSmoothUniModP f p →
      uniPointCount f (p ^ 2) = uniPointCount f p) ∧
    (∀ F : BiPoly, isSmoothBiModP F p →
      biPointCount F (p ^ 2) = p * biPointCount F p) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hlen : ∀ {α : Type} (l : List α) (P : α → Bool),
      (l.filter P).length = (l.map (fun a => if P a then 1 else 0)).sum := by
    intro α l P
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases P a <;> simp [ih]; omega
  constructor
  · -- Smooth univariate
    intro f hsm
    rw [(part3 p f hp1).2]
    unfold greenberg2UniCount uniPointCount
    rw [list_length_flatMap, hlen]
    apply list_sum_congr
    intro x0 hx0
    have hx0_lt : x0 < p := List.mem_range.mp hx0
    by_cases hv : evalUni f (Int.ofNat x0) % Int.ofNat p = 0
    · simp only [hv, decide_true, true_and, ite_true]
      exact linear_congr_unique_count p hp (evalUni f (Int.ofNat x0) / Int.ofNat p)
        (evalUni (derivUni f) (Int.ofNat x0)) (hsm x0 hx0_lt hv)
    · have hf : decide (evalUni f (Int.ofNat x0) % Int.ofNat p = 0) = false :=
        decide_eq_false hv
      rw [hf]
      have hall : ∀ x1 ∈ List.range p,
          decide (evalUni f (Int.ofNat x0) % Int.ofNat p = 0 ∧
            (evalUni f (Int.ofNat x0) / Int.ofNat p + evalUni (derivUni f) (Int.ofNat x0) * Int.ofNat x1) % Int.ofNat p = 0) = false := by
        intro x1 _; rw [decide_eq_false_iff_not]; intro h; exact hv h.1
      rw [list_filter_congr_length _ _ (fun _ => false) hall]
      simp
  · -- Smooth bivariate
    intro F hsm
    unfold biPointCount
    rw [Nat.pow_two, list_length_flatMap, list_length_flatMap]
    -- Rewrite LHS as 4-fold sum over (x0, y0, x1, y1)
    have hL1 : ((List.range (p * p)).map (fun x =>
        ((List.range (p * p)).filter (fun y => decide (evalBi F (Int.ofNat x) (Int.ofNat y) % Int.ofNat (p * p) = 0))).length)).sum =
        ((List.range p).map (fun x0 => ((List.range p).map (fun y0 =>
          ((List.range p).map (fun x1 => ((List.range p).filter (fun y1 =>
            decide (evalBi F (Int.ofNat x0 + Int.ofNat p * Int.ofNat x1) (Int.ofNat y0 + Int.ofNat p * Int.ofNat y1) % Int.ofNat (p * p) = 0))).length)).sum)).sum)).sum := by
      have hinner : ∀ x : Nat,
          ((List.range (p * p)).filter (fun y => decide (evalBi F (Int.ofNat x) (Int.ofNat y) % Int.ofNat (p * p) = 0))).length =
          ((List.range p).map (fun y0 => ((List.range p).filter (fun y1 =>
            decide (evalBi F (Int.ofNat x) (Int.ofNat y0 + Int.ofNat p * Int.ofNat y1) % Int.ofNat (p * p) = 0))).length)).sum := by
        intro x
        rw [list_range_mul p p, list_filter_length_flatMap]
        have heq1 : ((List.range p).map (fun y1 =>
            (((List.range p).map (fun y0 => y1 * p + y0)).filter
              (fun y => decide (evalBi F (Int.ofNat x) (Int.ofNat y) % Int.ofNat (p * p) = 0))).length)).sum =
            ((List.range p).map (fun y1 => ((List.range p).map (fun y0 =>
              if decide (evalBi F (Int.ofNat x) (Int.ofNat y0 + Int.ofNat p * Int.ofNat y1) % Int.ofNat (p * p) = 0) then 1 else 0)).sum)).sum := by
          apply list_sum_congr
          intro y1 _
          rw [list_filter_length_map, hlen]
          apply list_sum_congr
          intro y0 _
          have : Int.ofNat (y1 * p + y0) = Int.ofNat y0 + Int.ofNat p * Int.ofNat y1 := by
            change Int.ofNat y1 * Int.ofNat p + Int.ofNat y0 = _
            rw [Int.add_comm, Int.mul_comm]
          rw [this]
        rw [heq1, list_sum_swap]
        apply list_sum_congr
        intro y0 _
        rw [hlen]
      rw [list_sum_congr _ _ _ (fun x _ => hinner x)]
      rw [list_range_mul p p, List.map_flatMap, list_sum_flatMap]
      -- Simplify map of map over x1, x0
      have hflat : ((List.range p).map (fun x1 =>
          (((List.range p).map (fun x0 => x1 * p + x0)).map (fun x =>
            ((List.range p).map (fun y0 => ((List.range p).filter (fun y1 =>
              decide (evalBi F (Int.ofNat x) (Int.ofNat y0 + Int.ofNat p * Int.ofNat y1) % Int.ofNat (p * p) = 0))).length)).sum)).sum)).sum =
          ((List.range p).map (fun x1 => ((List.range p).map (fun x0 =>
            ((List.range p).map (fun y0 => ((List.range p).filter (fun y1 =>
              decide (evalBi F (Int.ofNat x0 + Int.ofNat p * Int.ofNat x1) (Int.ofNat y0 + Int.ofNat p * Int.ofNat y1) % Int.ofNat (p * p) = 0))).length)).sum)).sum)).sum := by
        apply list_sum_congr
        intro x1 _
        rw [List.map_map]
        apply list_sum_congr
        intro x0 _
        dsimp only [Function.comp]
        have : Int.ofNat (x1 * p + x0) = Int.ofNat x0 + Int.ofNat p * Int.ofNat x1 := by
          change Int.ofNat x1 * Int.ofNat p + Int.ofNat x0 = _
          rw [Int.add_comm, Int.mul_comm]
        rw [this]
      rw [hflat, list_sum_swap]
      apply list_sum_congr
      intro x0 _
      rw [list_sum_swap]
    rw [hL1]
    -- Now show for each (x0, y0) that the inner (x1, y1) count is p * (if F(x0,y0) % p = 0 then 1 else 0)
    have hmul_sum : ∀ (l : List Nat) (f : Nat → Nat),
        p * (l.map f).sum = (l.map (fun a => p * f a)).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
    rw [hmul_sum]
    apply list_sum_congr
    intro x0 hx0
    have hx0_lt : x0 < p := List.mem_range.mp hx0
    rw [hlen, hmul_sum]
    apply list_sum_congr
    intro y0 hy0
    have hy0_lt : y0 < p := List.mem_range.mp hy0
    let v := evalBi F (Int.ofNat x0) (Int.ofNat y0)
    let fx := evalBi (derivBiX F) (Int.ofNat x0) (Int.ofNat y0)
    let fy := evalBi (derivBiY F) (Int.ofNat x0) (Int.ofNat y0)
    by_cases hv : v % Int.ofNat p = 0
    · have ht : decide (v % Int.ofNat p = 0) = true := decide_eq_true hv
      rw [ht]; simp only [ite_true, Nat.mul_one]
      rcases hsm x0 y0 hx0_lt hy0_lt hv with hfx | hfy
      · -- fx % p ≠ 0: swap x1 and y1, for each y1 unique x1
        have hswap : ((List.range p).map (fun x1 => ((List.range p).filter (fun y1 =>
            decide (evalBi F (Int.ofNat x0 + Int.ofNat p * Int.ofNat x1) (Int.ofNat y0 + Int.ofNat p * Int.ofNat y1) % Int.ofNat (p * p) = 0))).length)).sum =
            ((List.range p).map (fun y1 => ((List.range p).filter (fun x1 =>
              decide ((v / Int.ofNat p + fy * Int.ofNat y1 + fx * Int.ofNat x1) % Int.ofNat p = 0))).length)).sum := by
          have h1 : ((List.range p).map (fun x1 => ((List.range p).filter (fun y1 =>
              decide (evalBi F (Int.ofNat x0 + Int.ofNat p * Int.ofNat x1) (Int.ofNat y0 + Int.ofNat p * Int.ofNat y1) % Int.ofNat (p * p) = 0))).length)).sum =
              ((List.range p).map (fun x1 => ((List.range p).map (fun y1 =>
                if decide ((v / Int.ofNat p + fy * Int.ofNat y1 + fx * Int.ofNat x1) % Int.ofNat p = 0) then 1 else 0)).sum)).sum := by
            apply list_sum_congr; intro x1 _
            rw [hlen]; apply list_sum_congr; intro y1 _
            rw [taylor_bi p F (Int.ofNat x0) (Int.ofNat x1) (Int.ofNat y0) (Int.ofNat y1)]
            have hiff : (v + Int.ofNat p * (fx * Int.ofNat x1 + fy * Int.ofNat y1)) % Int.ofNat (p * p) = 0 ↔
                (v / Int.ofNat p + fy * Int.ofNat y1 + fx * Int.ofNat x1) % Int.ofNat p = 0 := by
              have h := mod_p2_iff_greenberg p hp1 v (fx * Int.ofNat x1 + fy * Int.ofNat y1) 1
              rw [Int.mul_one] at h
              rw [h]
              have hcomm : v / Int.ofNat p + (fx * Int.ofNat x1 + fy * Int.ofNat y1) =
                  v / Int.ofNat p + fy * Int.ofNat y1 + fx * Int.ofNat x1 := by omega
              rw [hcomm]
              exact ⟨fun h' => h'.2, fun h' => ⟨hv, h'⟩⟩
            rw [decide_eq_decide.mpr hiff]
          rw [h1, list_sum_swap]
          apply list_sum_congr; intro y1 _; rw [hlen]
        rw [hswap]
        have h1 : ∀ y1 ∈ List.range p,
            ((List.range p).filter (fun x1 =>
              decide ((v / Int.ofNat p + fy * Int.ofNat y1 + fx * Int.ofNat x1) % Int.ofNat p = 0))).length = 1 :=
          fun y1 _ => linear_congr_unique_count p hp (v / Int.ofNat p + fy * Int.ofNat y1) fx hfx
        rw [list_sum_congr _ _ (fun _ => 1) h1, list_sum_map_const, List.length_range, Nat.mul_one]
      · -- fy % p ≠ 0: for each x1, unique y1
        have h1 : ∀ x1 ∈ List.range p,
            ((List.range p).filter (fun y1 =>
              decide (evalBi F (Int.ofNat x0 + Int.ofNat p * Int.ofNat x1) (Int.ofNat y0 + Int.ofNat p * Int.ofNat y1) % Int.ofNat (p * p) = 0))).length = 1 := by
          intro x1 _
          have heq : ((List.range p).filter (fun y1 =>
              decide (evalBi F (Int.ofNat x0 + Int.ofNat p * Int.ofNat x1) (Int.ofNat y0 + Int.ofNat p * Int.ofNat y1) % Int.ofNat (p * p) = 0))).length =
              ((List.range p).filter (fun y1 =>
                decide ((v / Int.ofNat p + fx * Int.ofNat x1 + fy * Int.ofNat y1) % Int.ofNat p = 0))).length := by
            apply list_filter_congr_length; intro y1 _
            rw [taylor_bi p F (Int.ofNat x0) (Int.ofNat x1) (Int.ofNat y0) (Int.ofNat y1)]
            have hiff : (v + Int.ofNat p * (fx * Int.ofNat x1 + fy * Int.ofNat y1)) % Int.ofNat (p * p) = 0 ↔
                (v / Int.ofNat p + fx * Int.ofNat x1 + fy * Int.ofNat y1) % Int.ofNat p = 0 := by
              have h := mod_p2_iff_greenberg p hp1 v (fx * Int.ofNat x1 + fy * Int.ofNat y1) 1
              rw [Int.mul_one] at h
              rw [h]
              have hcomm : v / Int.ofNat p + (fx * Int.ofNat x1 + fy * Int.ofNat y1) =
                  v / Int.ofNat p + fx * Int.ofNat x1 + fy * Int.ofNat y1 := by omega
              rw [hcomm]
              exact ⟨fun h' => h'.2, fun h' => ⟨hv, h'⟩⟩
            exact decide_eq_decide.mpr hiff
          rw [heq]
          exact linear_congr_unique_count p hp (v / Int.ofNat p + fx * Int.ofNat x1) fy hfy
        rw [list_sum_congr _ _ (fun _ => 1) h1, list_sum_map_const, List.length_range, Nat.mul_one]
    · have hf : decide (v % Int.ofNat p = 0) = false := decide_eq_false hv
      rw [hf]; simp only [Bool.false_eq_true, ite_false, Nat.mul_zero]
      have h0 : ∀ x1 ∈ List.range p,
          ((List.range p).filter (fun y1 =>
            decide (evalBi F (Int.ofNat x0 + Int.ofNat p * Int.ofNat x1) (Int.ofNat y0 + Int.ofNat p * Int.ofNat y1) % Int.ofNat (p * p) = 0))).length = 0 := by
        intro x1 _
        have hall : ∀ y1 ∈ List.range p,
            decide (evalBi F (Int.ofNat x0 + Int.ofNat p * Int.ofNat x1) (Int.ofNat y0 + Int.ofNat p * Int.ofNat y1) % Int.ofNat (p * p) = 0) = false := by
          intro y1 _
          rw [taylor_bi p F (Int.ofNat x0) (Int.ofNat x1) (Int.ofNat y0) (Int.ofNat y1), decide_eq_false_iff_not]
          intro h
          have h1 := (mod_p2_iff_greenberg p hp1 v (fx * Int.ofNat x1 + fy * Int.ofNat y1) 1).mp (by rwa [Int.mul_one])
          exact hv h1.1
        rw [list_filter_congr_length _ _ (fun _ => false) hall]
        simp
      rw [list_sum_congr _ _ (fun _ => 0) h0, list_sum_map_const, Nat.mul_zero]

end OMA.S_mo_301959

theorem OMA.solution : type_of% @OMA.S_mo_301959.main :=
  ⟨OMA.S_mo_301959.part1, OMA.S_mo_301959.part2, OMA.S_mo_301959.part3, OMA.S_mo_301959.part4⟩
