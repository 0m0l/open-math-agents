import OMAStatements.S_oeis_a189124
import Mathlib.NumberTheory.LucasPrimality

open OMA.S_oeis_a189124

namespace OMA.P_oeis_a189124

lemma expr_value_pos (e : Expr) : 0 < e.value := by
  induction e with
  | one => decide
  | add a b iha ihb => simp only [Expr.value]; omega
  | mul a b iha ihb => simp only [Expr.value]; exact Nat.mul_pos iha ihb

lemma expr_cost_pos (e : Expr) : 0 < e.cost := by
  induction e with
  | one => decide
  | add a b iha ihb => simp only [Expr.cost]; omega
  | mul a b iha ihb => simp only [Expr.cost]; omega

lemma exists_expr_of_pos (n : ℕ) (hn : 0 < n) : ∃ e : Expr, e.value = n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨.one, rfl⟩
    | succ k =>
      obtain ⟨e, he⟩ := ih (Nat.succ_pos k)
      exact ⟨.add e .one, by simp [Expr.value, he]⟩

lemma complexity_le_of_expr (e : Expr) : complexity e.value ≤ e.cost :=
  Nat.sInf_le ⟨e, rfl, rfl⟩

lemma complexity_mem (n : ℕ) (hn : 0 < n) :
    ∃ e : Expr, e.value = n ∧ e.cost = complexity n := by
  obtain ⟨e0, he0⟩ := exists_expr_of_pos n hn
  have hne : Set.Nonempty {k | ∃ e : Expr, e.value = n ∧ e.cost = k} :=
    ⟨e0.cost, e0, he0, rfl⟩
  exact Nat.sInf_mem hne

lemma complexity_pos (n : ℕ) (hn : 0 < n) : 1 ≤ complexity n := by
  obtain ⟨e, _, hc⟩ := complexity_mem n hn
  have hpos := expr_cost_pos e
  omega

def maxVal (k : ℕ) : ℕ :=
  if k == 0 then 0
  else if k == 1 then 1
  else match k % 3 with
    | 0 => 3 ^ (k / 3)
    | 1 => 4 * 3 ^ ((k - 4) / 3)
    | _ => 2 * 3 ^ (k / 3)

lemma maxVal_add_three (k : ℕ) (hk : 2 ≤ k) : maxVal (k + 3) = 3 * maxVal k := by
  have hk0 : (k == 0) = false := by
    cases k with
    | zero => omega
    | succ _ => rfl
  have hk1 : (k == 1) = false := by
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ _ => rfl
  have hk30 : ((k + 3) == 0) = false := rfl
  have hk31 : ((k + 3) == 1) = false := rfl
  unfold maxVal
  rw [hk0, hk1, hk30, hk31]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hmod : (k + 3) % 3 = k % 3 := by omega
  rw [hmod]
  have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
  rcases Nat.lt_trichotomy (k % 3) 1 with h0 | h1 | h2
  · have hm : k % 3 = 0 := by omega
    rw [hm]
    change 3 ^ ((k + 3) / 3) = 3 * 3 ^ (k / 3)
    have hd : (k + 3) / 3 = k / 3 + 1 := by omega
    rw [hd, Nat.pow_succ, Nat.mul_comm]
  · rw [h1]
    change 4 * 3 ^ ((k + 3 - 4) / 3) = 3 * (4 * 3 ^ ((k - 4) / 3))
    have hk4 : 4 ≤ k := by omega
    have hd : (k + 3 - 4) / 3 = (k - 4) / 3 + 1 := by omega
    rw [hd, Nat.pow_succ]
    omega
  · have hm : k % 3 = 2 := by omega
    rw [hm]
    change 2 * 3 ^ ((k + 3) / 3) = 3 * (2 * 3 ^ (k / 3))
    have hd : (k + 3) / 3 = k / 3 + 1 := by omega
    rw [hd, Nat.pow_succ]
    omega

lemma maxVal_le_succ (k : ℕ) : maxVal k ≤ maxVal (k + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 5
    · match k with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | 4 => decide
    · have hk2 : 2 ≤ k - 3 := by omega
      have h1 : k = (k - 3) + 3 := by omega
      rw [h1, maxVal_add_three (k - 3) hk2]
      rw [show (k - 3) + 3 + 1 = (k - 3 + 1) + 3 by omega]
      rw [maxVal_add_three (k - 3 + 1) (by omega)]
      have hle := ih (k - 3) (by omega)
      omega

lemma maxVal_mono {a b : ℕ} (h : a ≤ b) : maxVal a ≤ maxVal b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (maxVal_le_succ _)

lemma maxVal_one_add (b : ℕ) (hb : 0 < b) : 1 + maxVal b ≤ maxVal (b + 1) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb5 : b < 5
    · match b with
      | 0 => omega
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | 4 => decide
    · have hb2 : 2 ≤ b - 3 := by omega
      have h1 : b = (b - 3) + 3 := by omega
      rw [h1, maxVal_add_three (b - 3) hb2]
      rw [show (b - 3) + 3 + 1 = (b - 3 + 1) + 3 by omega]
      rw [maxVal_add_three (b - 3 + 1) (by omega)]
      have hle := ih (b - 3) (by omega) (by omega)
      omega

lemma maxVal_mul_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    maxVal a * maxVal b ≤ maxVal (a + b) := by
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    rw [← hsum]
    by_cases ha5 : 5 ≤ a
    · have ha' : 2 ≤ a - 3 := by omega
      have h1 : a = (a - 3) + 3 := by omega
      have h2 : a + b = (a - 3 + b) + 3 := by omega
      rw [h2, maxVal_add_three (a - 3 + b) (by omega)]
      conv_lhs => rw [h1, maxVal_add_three (a - 3) ha']
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 3 (ih (a - 3 + b) (by omega) (a - 3) b (by omega) hb rfl)
    · by_cases hb5 : 5 ≤ b
      · have hb' : 2 ≤ b - 3 := by omega
        have h1 : b = (b - 3) + 3 := by omega
        have h2 : a + b = (a + (b - 3)) + 3 := by omega
        rw [h2, maxVal_add_three (a + (b - 3)) (by omega)]
        conv_lhs => rw [h1, maxVal_add_three (b - 3) hb']
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left 3 (ih (a + (b - 3)) (by omega) a (b - 3) ha (by omega) rfl)
      · match a, b with
        | 1, 1 => decide
        | 1, 2 => decide
        | 1, 3 => decide
        | 1, 4 => decide
        | 2, 1 => decide
        | 2, 2 => decide
        | 2, 3 => decide
        | 2, 4 => decide
        | 3, 1 => decide
        | 3, 2 => decide
        | 3, 3 => decide
        | 3, 4 => decide
        | 4, 1 => decide
        | 4, 2 => decide
        | 4, 3 => decide
        | 4, 4 => decide
        | 0, _ => omega
        | _, 0 => omega
        | a + 5, _ => omega
        | _, b + 5 => omega

lemma maxVal_add_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    maxVal a + maxVal b ≤ maxVal (a + b) := by
  by_cases ha1 : a = 1
  · subst ha1
    have hm1 : maxVal 1 = 1 := rfl
    rw [hm1, Nat.add_comm 1 b]
    exact maxVal_one_add b hb
  · by_cases hb1 : b = 1
    · subst hb1
      have hm1 : maxVal 1 = 1 := rfl
      rw [hm1, Nat.add_comm]
      exact maxVal_one_add a ha
    · have h2a : 2 ≤ maxVal a := Nat.le_trans (by decide : 2 ≤ maxVal 2) (maxVal_mono (by omega))
      have h2b : 2 ≤ maxVal b := Nat.le_trans (by decide : 2 ≤ maxVal 2) (maxVal_mono (by omega))
      have hsum_mul : maxVal a + maxVal b ≤ maxVal a * maxVal b := by nlinarith
      exact Nat.le_trans hsum_mul (maxVal_mul_le a b ha hb)

lemma expr_value_le_maxVal (e : Expr) : e.value ≤ maxVal e.cost := by
  induction e with
  | one => decide
  | add a b iha ihb =>
    simp only [Expr.value, Expr.cost]
    exact Nat.le_trans (Nat.add_le_add iha ihb)
      (maxVal_add_le a.cost b.cost (expr_cost_pos a) (expr_cost_pos b))
  | mul a b iha ihb =>
    simp only [Expr.value, Expr.cost]
    exact Nat.le_trans (Nat.mul_le_mul iha ihb)
      (maxVal_mul_le a.cost b.cost (expr_cost_pos a) (expr_cost_pos b))

lemma le_complexity_of_maxVal_lt {n r : ℕ} (hn : 0 < n) (h : maxVal (r - 1) < n) :
    r ≤ complexity n := by
  obtain ⟨e, hv, hc⟩ := complexity_mem n hn
  by_contra hlt
  have hle : e.cost ≤ r - 1 := by omega
  have hvm : n ≤ maxVal (r - 1) := by
    rw [← hv]
    exact Nat.le_trans (expr_value_le_maxVal e) (maxVal_mono hle)
  omega

def stepLB (n k d : ℕ) : ℕ :=
  if Nat.blt (maxVal (k + d)) n then k + d else k

lemma stepLB_lt (n k d : ℕ) (h : maxVal k < n) : maxVal (stepLB n k d) < n := by
  unfold stepLB
  cases hcmp : Nat.blt (maxVal (k + d)) n
  · simpa using h
  · simpa using (Nat.blt_eq.mp hcmp)

def selfridgeLB (n : ℕ) : ℕ :=
  if n == 0 then 0 else
  let k := 0
  let k := stepLB n k 32
  let k := stepLB n k 16
  let k := stepLB n k 8
  let k := stepLB n k 4
  let k := stepLB n k 2
  let k := stepLB n k 1
  k + 1

lemma selfridgeLB_le_complexity (n : ℕ) (hn : 0 < n) : selfridgeLB n ≤ complexity n := by
  apply le_complexity_of_maxVal_lt hn
  have hn0 : (n == 0) = false := by
    cases n with
    | zero => omega
    | succ _ => rfl
  unfold selfridgeLB
  rw [hn0]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
  have h0 : maxVal 0 < n := by simpa [maxVal] using hn
  exact stepLB_lt _ _ 1 (stepLB_lt _ _ 2 (stepLB_lt _ _ 4
    (stepLB_lt _ _ 8 (stepLB_lt _ _ 16 (stepLB_lt _ _ 32 h0)))))

def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, a, e, m, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * a) % m else acc
      powModAux fuel ((a * a) % m) (e / 2) m acc'

def powMod (a e m : ℕ) : ℕ :=
  powModAux 30 (a % m) e m (1 % m)

lemma powModAux_lt (fuel a e m acc : ℕ) (hm : 0 < m) (hacc : acc < m) :
    powModAux fuel a e m acc < m := by
  induction fuel generalizing a e acc with
  | zero => exact hacc
  | succ fuel ih =>
    unfold powModAux
    cases (e == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih
      cases (e % 2 == 1)
      · exact hacc
      · exact Nat.mod_lt _ hm
    · exact hacc

lemma powMod_lt (a e m : ℕ) (hm : 0 < m) : powMod a e m < m :=
  powModAux_lt 30 (a % m) e m (1 % m) hm (Nat.mod_lt 1 hm)

lemma powModAux_zmod (fuel a e m acc : ℕ) (he : e < 2 ^ fuel) :
    (powModAux fuel a e m acc : ZMod m) = (acc : ZMod m) * (a : ZMod m) ^ e := by
  induction fuel generalizing a e acc with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | succ fuel ih =>
    unfold powModAux
    cases h0 : (e == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have he2 : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at he
        omega
      rw [ih _ _ _ he2]
      cases hodd : (e % 2 == 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : e % 2 ≠ 1 := by
          intro h1
          rw [h1] at hodd
          cases hodd
        have hdecomp : 2 * (e / 2) = e := by omega
        rw [ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul, hdecomp]
      · simp only [↓reduceIte]
        have hodd' : e % 2 = 1 := by simpa using hodd
        have hdecomp : 2 * (e / 2) + 1 = e := by omega
        rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul,
          ← sq, ← pow_mul, mul_assoc, ← pow_succ', hdecomp]
    · simp only [↓reduceIte]
      have he0 : e = 0 := by simpa using h0
      subst he0
      simp

lemma powMod_zmod (a e m : ℕ) (he : e < 2 ^ 30) :
    (powMod a e m : ZMod m) = (a : ZMod m) ^ e := by
  unfold powMod
  rw [powModAux_zmod 30 (a % m) e m (1 % m) he, ZMod.natCast_mod, ZMod.natCast_mod,
    Nat.cast_one, one_mul]

lemma zmod_pow_eq_one_of_powMod (a e m : ℕ) (he : e < 2 ^ 30) (h : powMod a e m = 1) :
    (a : ZMod m) ^ e = 1 := by
  rw [← powMod_zmod a e m he, h, Nat.cast_one]

lemma zmod_pow_ne_one_of_powMod (a e m : ℕ) (hm : 1 < m) (he : e < 2 ^ 30)
    (h : powMod a e m ≠ 1) : (a : ZMod m) ^ e ≠ 1 := by
  intro heq
  rw [← powMod_zmod a e m he] at heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, show (1 : ZMod m) = ((1 : ℕ) : ZMod m) from Nat.cast_one.symm, ZMod.val_natCast] at hv
  have hlt := powMod_lt a e m (by omega)
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hm] at hv
  exact h hv

def prodPE : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodPE rest

lemma prime_dvd_prodPE (qs : List (ℕ × ℕ)) (hqs : ∀ x ∈ qs, Nat.Prime x.1)
    (q : ℕ) (hq : Nat.Prime q) (hdvd : q ∣ prodPE qs) : ∃ e, (q, e) ∈ qs := by
  induction qs with
  | nil =>
    exfalso
    exact hq.not_dvd_one hdvd
  | cons x rest ih =>
    rcases x with ⟨p, e⟩
    simp only [prodPE] at hdvd
    have hp : Nat.Prime p := hqs (p, e) (List.mem_cons_self ..)
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqp : q ∣ p := hq.dvd_of_dvd_pow h1
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      subst heq
      exact ⟨e, List.mem_cons_self ..⟩
    · obtain ⟨e', he'⟩ := ih (fun y hy => hqs y (List.mem_cons_of_mem _ hy)) h2
      exact ⟨e', List.mem_cons_of_mem _ he'⟩

inductive PrimeTree where
  | leaf : PrimeTree
  | node (p a : ℕ) (qs : List (ℕ × ℕ)) (l r : PrimeTree) : PrimeTree

abbrev PL := PrimeTree.leaf
abbrev PN := PrimeTree.node

def memPrimeTree : PrimeTree → ℕ → Bool
  | .leaf, _ => false
  | .node p _ _ l r, q =>
    if q == p then true
    else if Nat.blt q p then memPrimeTree l q
    else memPrimeTree r q

inductive NodeInPrimeTree (p a : ℕ) (qs : List (ℕ × ℕ)) : PrimeTree → Prop where
  | here (l r : PrimeTree) : NodeInPrimeTree p a qs (.node p a qs l r)
  | left {p' a' qs' l r} : NodeInPrimeTree p a qs l → NodeInPrimeTree p a qs (.node p' a' qs' l r)
  | right {p' a' qs' l r} : NodeInPrimeTree p a qs r → NodeInPrimeTree p a qs (.node p' a' qs' l r)

lemma memPrimeTree_spec (T : PrimeTree) (q : ℕ) (h : memPrimeTree T q = true) :
    ∃ a qs, NodeInPrimeTree q a qs T := by
  induction T with
  | leaf => cases h
  | node p a qs l r ihl ihr =>
    unfold memPrimeTree at h
    cases heq : (q == p)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      cases hlt : Nat.blt q p
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a', qs', hn⟩ := ihr h
        exact ⟨a', qs', NodeInPrimeTree.right hn⟩
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨a', qs', hn⟩ := ihl h
        exact ⟨a', qs', NodeInPrimeTree.left hn⟩
    · have hqp : q = p := by simpa using heq
      subst hqp
      exact ⟨a, qs, NodeInPrimeTree.here l r⟩

def checkPrimeNode (root : PrimeTree) (p a : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 p &&
  Nat.blt p 1073741824 &&
  (prodPE qs == p - 1) &&
  (powMod a (p - 1) p == 1) &&
  qs.all (fun pe =>
    Nat.blt pe.1 p &&
    memPrimeTree root pe.1 &&
    !(powMod a ((p - 1) / pe.1) p == 1))

def checkPrimeTree (root : PrimeTree) : PrimeTree → Bool
  | .leaf => true
  | .node p a qs l r =>
    checkPrimeNode root p a qs && checkPrimeTree root l && checkPrimeTree root r

lemma checkPrimeTree_spec (root T : PrimeTree) (h : checkPrimeTree root T = true)
    {p a qs} (hn : NodeInPrimeTree p a qs T) : checkPrimeNode root p a qs = true := by
  induction hn with
  | here l r =>
    simp only [checkPrimeTree, Bool.and_eq_true] at h
    exact h.1.1
  | left _ ih =>
    simp only [checkPrimeTree, Bool.and_eq_true] at h
    exact ih h.1.2
  | right _ ih =>
    simp only [checkPrimeTree, Bool.and_eq_true] at h
    exact ih h.2

lemma primeTree_sound (root : PrimeTree) (hcheck : checkPrimeTree root root = true) :
    ∀ p, memPrimeTree root p = true → Nat.Prime p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hmem
    obtain ⟨a, qs, hnode⟩ := memPrimeTree_spec root p hmem
    have hcn := checkPrimeTree_spec root root hcheck hnode
    simp only [checkPrimeNode, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcn
    have hp1 : 1 < p := Nat.blt_eq.mp hcn.1.1.1.1
    have hpbig : p < 2 ^ 30 := Nat.blt_eq.mp hcn.1.1.1.2
    have hprod : prodPE qs = p - 1 := by simpa using hcn.1.1.2
    have hpow1 : powMod a (p - 1) p = 1 := by simpa using hcn.1.2
    have hqs := hcn.2
    have hqs_prime : ∀ x ∈ qs, Nat.Prime x.1 := by
      intro x hx
      have hx' := hqs x hx
      exact ih x.1 (Nat.blt_eq.mp hx'.1.1) hx'.1.2
    apply lucas_primality p (a : ZMod p)
    · exact zmod_pow_eq_one_of_powMod a (p - 1) p (by omega) hpow1
    · intro q hq hqdvd
      rw [← hprod] at hqdvd
      obtain ⟨e, hmemq⟩ := prime_dvd_prodPE qs hqs_prime q hq hqdvd
      have hq' := hqs (q, e) hmemq
      have hne : powMod a ((p - 1) / q) p ≠ 1 := by
        intro heq
        have hb : (powMod a ((p - 1) / q) p == 1) = true := by simpa using heq
        rw [hb] at hq'
        exact Bool.noConfusion hq'.2
      have hdivlt : (p - 1) / q < 2 ^ 30 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      exact zmod_pow_ne_one_of_powMod a ((p - 1) / q) p hp1 hdivlt hne

def powList (p : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | e + 1 => 1 :: (powList p e).map (p * ·)

lemma mem_powList (p e k : ℕ) (hk : k ≤ e) : p ^ k ∈ powList p e := by
  induction e generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [powList]
  | succ e ih =>
    cases k with
    | zero => simp [powList]
    | succ k =>
      simp only [powList, List.mem_cons, List.mem_map]
      right
      refine ⟨p ^ k, ih k (by omega), ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]

def divisorsPE : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let ds := divisorsPE rest
    (powList p e).flatMap (fun pe => ds.map (pe * ·))

lemma dvd_pow_mul (p e m d : ℕ) (hp : Nat.Prime p) (hd : d ∣ p ^ e * m) :
    ∃ k ≤ e, ∃ d2, d2 ∣ m ∧ d = p ^ k * d2 := by
  induction e generalizing d with
  | zero =>
    refine ⟨0, Nat.le_refl 0, d, ?_, by simp⟩
    simpa using hd
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, Nat.mul_assoc] at hd
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨d', rfl⟩
      have hd' : d' ∣ p ^ e * m := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
      obtain ⟨k, hke, d2, hd2, heq⟩ := ih d' hd'
      refine ⟨k + 1, by omega, d2, hd2, ?_⟩
      rw [heq, Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]
    · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hd' : d ∣ p ^ e * m := hcop.dvd_of_dvd_mul_left hd
      obtain ⟨k, hke, d2, hd2, heq⟩ := ih d hd'
      exact ⟨k, by omega, d2, hd2, heq⟩

lemma mem_divisorsPE (ps : List (ℕ × ℕ)) (hps : ∀ x ∈ ps, Nat.Prime x.1)
    (d : ℕ) (hd : d ∣ prodPE ps) : d ∈ divisorsPE ps := by
  induction ps generalizing d with
  | nil =>
    simp only [prodPE, Nat.dvd_one] at hd
    subst hd
    simp [divisorsPE]
  | cons x rest ih =>
    rcases x with ⟨p, e⟩
    simp only [prodPE] at hd
    have hp : Nat.Prime p := hps (p, e) (List.mem_cons_self ..)
    obtain ⟨k, hke, d2, hd2, rfl⟩ := dvd_pow_mul p e (prodPE rest) d hp hd
    simp only [divisorsPE, List.mem_flatMap, List.mem_map]
    exact ⟨p ^ k, mem_powList p e k hke, d2,
      ih (fun y hy => hps y (List.mem_cons_of_mem _ hy)) d2 hd2, rfl⟩

inductive CertTree where
  | leaf : CertTree
  | node (n r : ℕ) (ps : List (ℕ × ℕ)) (l rsub : CertTree) : CertTree

abbrev CL := CertTree.leaf
abbrev CN := CertTree.node

def lookupCert : CertTree → ℕ → ℕ
  | .leaf, _ => 0
  | .node n r _ l rsub, m =>
    if m == n then r
    else if Nat.blt m n then lookupCert l m
    else lookupCert rsub m

def boundCert (T : CertTree) (m : ℕ) : ℕ :=
  let r := lookupCert T m
  if r == 0 then selfridgeLB m else r

inductive NodeInCert (n r : ℕ) (ps : List (ℕ × ℕ)) : CertTree → Prop where
  | here (l rsub : CertTree) : NodeInCert n r ps (.node n r ps l rsub)
  | left {n' r' ps' l rsub} : NodeInCert n r ps l → NodeInCert n r ps (.node n' r' ps' l rsub)
  | right {n' r' ps' l rsub} : NodeInCert n r ps rsub → NodeInCert n r ps (.node n' r' ps' l rsub)

lemma lookupCert_spec (T : CertTree) (m r : ℕ) (h : lookupCert T m = r) (hr : 0 < r) :
    ∃ ps, NodeInCert m r ps T := by
  induction T with
  | leaf =>
    simp only [lookupCert] at h
    omega
  | node n r' ps l rsub ihl ihr =>
    unfold lookupCert at h
    cases heq : (m == n)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      cases hlt : Nat.blt m n
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨ps', hn⟩ := ihr h
        exact ⟨ps', NodeInCert.right hn⟩
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨ps', hn⟩ := ihl h
        exact ⟨ps', NodeInCert.left hn⟩
    · simp only [heq, ↓reduceIte] at h
      have hmn : m = n := by simpa using heq
      subst hmn
      subst h
      exact ⟨ps, NodeInCert.here l rsub⟩

lemma one_step_lower_bound
    (hneg : ¬ ∃ n : ℕ, 2 ≤ n ∧ complexity n < complexity (n - 1) + 1 ∧
      ∀ x y : ℕ, 0 < x → 0 < y → x * y = n → complexity n < complexity x + complexity y)
    (n r : ℕ) (hn : 2 ≤ n)
    (hpred : r ≤ complexity (n - 1) + 1)
    (hmul : ∀ d q : ℕ, 1 < d → 1 < q → d * q = n → r ≤ complexity d + complexity q) :
    r ≤ complexity n := by
  by_contra hlt
  apply hneg
  refine ⟨n, hn, by omega, ?_⟩
  intro x y hx hy hxy
  by_cases hx1 : x = 1
  · subst hx1
    rw [Nat.one_mul] at hxy
    subst hxy
    have hc1 := complexity_pos 1 (by decide)
    omega
  · by_cases hy1 : y = 1
    · subst hy1
      rw [Nat.mul_one] at hxy
      subst hxy
      have hc1 := complexity_pos 1 (by decide)
      omega
    · have hm := hmul x y (by omega) (by omega) hxy
      omega

def checkCertNode (root : CertTree) (pt : PrimeTree) (n r : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 2 n &&
  Nat.ble r (boundCert root (n - 1) + 1) &&
  (prodPE ps == n) &&
  ps.all (fun pe => memPrimeTree pt pe.1) &&
  (divisorsPE ps).all (fun d =>
    if Nat.blt 1 d && Nat.ble (d * d) n then
      Nat.ble r (boundCert root d + boundCert root (n / d))
    else true)

def checkCertTree (root : CertTree) (pt : PrimeTree) : CertTree → Bool
  | .leaf => true
  | .node n r ps l rsub =>
    checkCertNode root pt n r ps && checkCertTree root pt l && checkCertTree root pt rsub

lemma checkCertTree_spec (root : CertTree) (pt : PrimeTree) (T : CertTree)
    (h : checkCertTree root pt T = true) {n r ps} (hn : NodeInCert n r ps T) :
    checkCertNode root pt n r ps = true := by
  induction hn with
  | here l rsub =>
    simp only [checkCertTree, Bool.and_eq_true] at h
    exact h.1.1
  | left _ ih =>
    simp only [checkCertTree, Bool.and_eq_true] at h
    exact ih h.1.2
  | right _ ih =>
    simp only [checkCertTree, Bool.and_eq_true] at h
    exact ih h.2

lemma certTree_sound
    (hneg : ¬ ∃ n : ℕ, 2 ≤ n ∧ complexity n < complexity (n - 1) + 1 ∧
      ∀ x y : ℕ, 0 < x → 0 < y → x * y = n → complexity n < complexity x + complexity y)
    (root : CertTree) (pt : PrimeTree)
    (hpt : checkPrimeTree pt pt = true)
    (hct : checkCertTree root pt root = true) :
    ∀ m, 0 < m → boundCert root m ≤ complexity m := by
  have hprimes := primeTree_sound pt hpt
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    unfold boundCert
    cases hr : lookupCert root m with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte]
      exact selfridgeLB_le_complexity m hm
    | succ r0 =>
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
      obtain ⟨ps, hnode⟩ := lookupCert_spec root m (r0 + 1) hr (Nat.succ_pos r0)
      have hcn := checkCertTree_spec root pt root hct hnode
      simp only [checkCertNode, Bool.and_eq_true, List.all_eq_true] at hcn
      have hm2 : 2 ≤ m := Nat.ble_eq.mp hcn.1.1.1.1
      have hpredb : r0 + 1 ≤ boundCert root (m - 1) + 1 := Nat.ble_eq.mp hcn.1.1.1.2
      have hprod : prodPE ps = m := by simpa using hcn.1.1.2
      have hps_prime : ∀ x ∈ ps, Nat.Prime x.1 := fun x hx => hprimes x.1 (hcn.1.2 x hx)
      have hdivs := hcn.2
      apply one_step_lower_bound hneg m (r0 + 1) hm2
      · have ihpred := ih (m - 1) (by omega) (by omega)
        omega
      · intro d q hd1 hq1 hmul
        have hdlt : d < m := by nlinarith
        have hqlt : q < m := by nlinarith
        have ihd := ih d hdlt (by omega)
        have ihq := ih q hqlt (by omega)
        by_cases hdq : d ≤ q
        · have hd_dvd : d ∣ prodPE ps := by rw [hprod]; exact ⟨q, hmul.symm⟩
          have hd_mem : d ∈ divisorsPE ps := mem_divisorsPE ps hps_prime d hd_dvd
          have hcheck := hdivs d hd_mem
          have hdd : d * d ≤ m := by rw [← hmul]; exact Nat.mul_le_mul_left d hdq
          have hcond : Nat.blt 1 d = true ∧ Nat.ble (d * d) m = true :=
            ⟨Nat.blt_eq.mpr hd1, Nat.ble_eq.mpr hdd⟩
          rw [if_pos hcond] at hcheck
          have hle := Nat.ble_eq.mp hcheck
          have hdiv : m / d = q := by
            rw [← hmul, Nat.mul_div_cancel_left q (by omega)]
          rw [hdiv] at hle
          omega
        · have hqd : q ≤ d := by omega
          have hq_dvd : q ∣ prodPE ps := by rw [hprod]; exact ⟨d, by rw [Nat.mul_comm, hmul]⟩
          have hq_mem : q ∈ divisorsPE ps := mem_divisorsPE ps hps_prime q hq_dvd
          have hcheck := hdivs q hq_mem
          have hqq : q * q ≤ m := by rw [← hmul]; exact Nat.mul_le_mul_right q hqd
          have hcond : Nat.blt 1 q = true ∧ Nat.ble (q * q) m = true :=
            ⟨Nat.blt_eq.mpr hq1, Nat.ble_eq.mpr hqq⟩
          rw [if_pos hcond] at hcheck
          have hle := Nat.ble_eq.mp hcheck
          have hdiv : m / q = d := by
            rw [← hmul, Nat.mul_div_cancel d (by omega)]
          rw [hdiv] at hle
          omega

def primeT0 : PrimeTree :=
  (PN 317 2 [(2,2),(79,1)] (PN 137 3 [(2,3),(17,1)] (PN 59 2 [(2,1),(29,1)] (PN 23 5 [(2,1),(11,1)] (PN 11 2 [(2,1),(5,1)] (PN 5 2 [(2,2)] (PN 3 2 [(2,1)] (PN 2 1 [] PL PL) PL) (PN 7 3 [(2,1),(3,1)] PL PL)) (PN 17 3 [(2,4)] (PN 13 2 [(2,2),(3,1)] PL PL) (PN 19 2 [(2,1),(3,2)] PL PL))) (PN 41 6 [(2,3),(5,1)] (PN 31 3 [(2,1),(3,1),(5,1)] (PN 29 2 [(2,2),(7,1)] PL PL) (PN 37 2 [(2,2),(3,2)] PL PL)) (PN 47 5 [(2,1),(23,1)] (PN 43 3 [(2,1),(3,1),(7,1)] PL PL) (PN 53 2 [(2,2),(13,1)] PL PL)))) (PN 97 5 [(2,5),(3,1)] (PN 73 5 [(2,3),(3,2)] (PN 67 2 [(2,1),(3,1),(11,1)] (PN 61 2 [(2,2),(3,1),(5,1)] PL PL) (PN 71 7 [(2,1),(5,1),(7,1)] PL PL)) (PN 83 2 [(2,1),(41,1)] (PN 79 3 [(2,1),(3,1),(13,1)] PL PL) (PN 89 3 [(2,3),(11,1)] PL PL))) (PN 109 6 [(2,2),(3,3)] (PN 103 5 [(2,1),(3,1),(17,1)] (PN 101 2 [(2,2),(5,2)] PL PL) (PN 107 2 [(2,1),(53,1)] PL PL)) (PN 127 3 [(2,1),(3,2),(7,1)] (PN 113 3 [(2,4),(7,1)] PL PL) (PN 131 2 [(2,1),(5,1),(13,1)] PL PL))))) (PN 227 2 [(2,1),(113,1)] (PN 179 2 [(2,1),(89,1)] (PN 157 5 [(2,2),(3,1),(13,1)] (PN 149 2 [(2,2),(37,1)] (PN 139 2 [(2,1),(3,1),(23,1)] PL PL) (PN 151 6 [(2,1),(3,1),(5,2)] PL PL)) (PN 167 5 [(2,1),(83,1)] (PN 163 2 [(2,1),(3,4)] PL PL) (PN 173 2 [(2,2),(43,1)] PL PL))) (PN 197 2 [(2,2),(7,2)] (PN 191 19 [(2,1),(5,1),(19,1)] (PN 181 2 [(2,2),(3,2),(5,1)] PL PL) (PN 193 5 [(2,6),(3,1)] PL PL)) (PN 211 2 [(2,1),(3,1),(5,1),(7,1)] (PN 199 3 [(2,1),(3,2),(11,1)] PL PL) (PN 223 3 [(2,1),(3,1),(37,1)] PL PL)))) (PN 269 2 [(2,2),(67,1)] (PN 241 7 [(2,4),(3,1),(5,1)] (PN 233 3 [(2,3),(29,1)] (PN 229 6 [(2,2),(3,1),(19,1)] PL PL) (PN 239 7 [(2,1),(7,1),(17,1)] PL PL)) (PN 257 3 [(2,8)] (PN 251 6 [(2,1),(5,3)] PL PL) (PN 263 5 [(2,1),(131,1)] PL PL))) (PN 283 3 [(2,1),(3,1),(47,1)] (PN 277 5 [(2,2),(3,1),(23,1)] (PN 271 6 [(2,1),(3,3),(5,1)] PL PL) (PN 281 3 [(2,3),(5,1),(7,1)] PL PL)) (PN 307 5 [(2,1),(3,2),(17,1)] (PN 293 2 [(2,2),(73,1)] PL PL) (PN 313 10 [(2,3),(3,1),(13,1)] PL PL)))))) (PN 577 5 [(2,6),(3,2)] (PN 431 7 [(2,1),(5,1),(43,1)] (PN 373 2 [(2,2),(3,1),(31,1)] (PN 349 2 [(2,2),(3,1),(29,1)] (PN 337 10 [(2,4),(3,1),(7,1)] (PN 331 3 [(2,1),(3,1),(5,1),(11,1)] PL PL) (PN 347 2 [(2,1),(173,1)] PL PL)) (PN 359 7 [(2,1),(179,1)] (PN 353 3 [(2,5),(11,1)] PL PL) (PN 367 6 [(2,1),(3,1),(61,1)] PL PL))) (PN 397 5 [(2,2),(3,2),(11,1)] (PN 383 5 [(2,1),(191,1)] (PN 379 2 [(2,1),(3,3),(7,1)] PL PL) (PN 389 2 [(2,2),(97,1)] PL PL)) (PN 419 2 [(2,1),(11,1),(19,1)] (PN 401 3 [(2,4),(5,2)] PL PL) (PN 421 2 [(2,2),(3,1),(5,1),(7,1)] PL PL)))) (PN 479 13 [(2,1),(239,1)] (PN 457 13 [(2,3),(3,1),(19,1)] (PN 443 2 [(2,1),(13,1),(17,1)] (PN 439 15 [(2,1),(3,1),(73,1)] PL PL) (PN 449 3 [(2,6),(7,1)] PL PL)) (PN 463 3 [(2,1),(3,1),(7,1),(11,1)] (PN 461 2 [(2,2),(5,1),(23,1)] PL PL) (PN 467 2 [(2,1),(233,1)] PL PL))) (PN 521 3 [(2,3),(5,1),(13,1)] (PN 499 7 [(2,1),(3,1),(83,1)] (PN 491 2 [(2,1),(5,1),(7,2)] PL PL) (PN 509 2 [(2,2),(127,1)] PL PL)) (PN 547 2 [(2,1),(3,1),(7,1),(13,1)] (PN 523 2 [(2,1),(3,2),(29,1)] PL PL) (PN 563 2 [(2,1),(281,1)] PL PL))))) (PN 677 2 [(2,2),(13,2)] (PN 619 2 [(2,1),(3,1),(103,1)] (PN 601 7 [(2,3),(3,1),(5,2)] (PN 593 3 [(2,4),(37,1)] (PN 587 2 [(2,1),(293,1)] PL PL) (PN 599 7 [(2,1),(13,1),(23,1)] PL PL)) (PN 613 2 [(2,2),(3,2),(17,1)] (PN 607 3 [(2,1),(3,1),(101,1)] PL PL) (PN 617 3 [(2,3),(7,1),(11,1)] PL PL))) (PN 647 5 [(2,1),(17,1),(19,1)] (PN 641 3 [(2,7),(5,1)] (PN 631 3 [(2,1),(3,2),(5,1),(7,1)] PL PL) (PN 643 11 [(2,1),(3,1),(107,1)] PL PL)) (PN 659 2 [(2,1),(7,1),(47,1)] (PN 653 2 [(2,2),(163,1)] PL PL) (PN 661 2 [(2,2),(3,1),(5,1),(11,1)] PL PL)))) (PN 739 3 [(2,1),(3,2),(41,1)] (PN 709 2 [(2,2),(3,1),(59,1)] (PN 691 3 [(2,1),(3,1),(5,1),(23,1)] (PN 683 5 [(2,1),(11,1),(31,1)] PL PL) (PN 701 2 [(2,2),(5,2),(7,1)] PL PL)) (PN 727 5 [(2,1),(3,1),(11,2)] (PN 719 11 [(2,1),(359,1)] PL PL) (PN 733 6 [(2,2),(3,1),(61,1)] PL PL))) (PN 769 11 [(2,8),(3,1)] (PN 757 2 [(2,2),(3,3),(7,1)] (PN 743 5 [(2,1),(7,1),(53,1)] PL PL) (PN 761 6 [(2,3),(5,1),(19,1)] PL PL)) (PN 797 2 [(2,2),(199,1)] (PN 787 2 [(2,1),(3,1),(131,1)] PL PL) (PN 809 3 [(2,3),(101,1)] PL PL)))))))

def primeT1 : PrimeTree :=
  (PN 1657 11 [(2,3),(3,2),(23,1)] (PN 1181 7 [(2,2),(5,1),(59,1)] (PN 971 6 [(2,1),(5,1),(97,1)] (PN 881 3 [(2,4),(5,1),(11,1)] (PN 857 3 [(2,3),(107,1)] (PN 829 2 [(2,2),(3,2),(23,1)] (PN 827 2 [(2,1),(7,1),(59,1)] PL PL) (PN 853 2 [(2,2),(3,1),(71,1)] PL PL)) (PN 863 5 [(2,1),(431,1)] (PN 859 2 [(2,1),(3,1),(11,1),(13,1)] PL PL) (PN 877 2 [(2,2),(3,1),(73,1)] PL PL))) (PN 937 5 [(2,3),(3,2),(13,1)] (PN 911 17 [(2,1),(5,1),(7,1),(13,1)] (PN 907 2 [(2,1),(3,1),(151,1)] PL PL) (PN 919 7 [(2,1),(3,3),(17,1)] PL PL)) (PN 947 2 [(2,1),(11,1),(43,1)] (PN 941 2 [(2,2),(5,1),(47,1)] PL PL) (PN 953 3 [(2,3),(7,1),(17,1)] PL PL)))) (PN 1069 6 [(2,2),(3,1),(89,1)] (PN 1019 2 [(2,1),(509,1)] (PN 997 7 [(2,2),(3,1),(83,1)] (PN 977 3 [(2,4),(61,1)] PL PL) (PN 1009 11 [(2,4),(3,2),(7,1)] PL PL)) (PN 1031 14 [(2,1),(5,1),(103,1)] (PN 1021 10 [(2,2),(3,1),(5,1),(17,1)] PL PL) (PN 1061 2 [(2,2),(5,1),(53,1)] PL PL))) (PN 1129 11 [(2,3),(3,1),(47,1)] (PN 1117 2 [(2,2),(3,2),(31,1)] (PN 1087 3 [(2,1),(3,1),(181,1)] PL PL) (PN 1123 2 [(2,1),(3,1),(11,1),(17,1)] PL PL)) (PN 1163 5 [(2,1),(7,1),(83,1)] (PN 1151 17 [(2,1),(5,2),(23,1)] PL PL) (PN 1171 2 [(2,1),(3,2),(5,1),(13,1)] PL PL))))) (PN 1399 13 [(2,1),(3,1),(233,1)] (PN 1289 6 [(2,3),(7,1),(23,1)] (PN 1229 2 [(2,2),(307,1)] (PN 1201 11 [(2,4),(3,1),(5,2)] (PN 1193 3 [(2,3),(149,1)] PL PL) (PN 1223 5 [(2,1),(13,1),(47,1)] PL PL)) (PN 1259 2 [(2,1),(17,1),(37,1)] (PN 1231 3 [(2,1),(3,1),(5,1),(41,1)] PL PL) (PN 1279 3 [(2,1),(3,2),(71,1)] PL PL))) (PN 1319 13 [(2,1),(659,1)] (PN 1297 10 [(2,4),(3,4)] (PN 1291 2 [(2,1),(3,1),(5,1),(43,1)] PL PL) (PN 1301 2 [(2,2),(5,2),(13,1)] PL PL)) (PN 1361 3 [(2,4),(5,1),(17,1)] (PN 1327 3 [(2,1),(3,1),(13,1),(17,1)] PL PL) (PN 1381 2 [(2,2),(3,1),(5,1),(23,1)] PL PL)))) (PN 1453 2 [(2,2),(3,1),(11,2)] (PN 1429 6 [(2,2),(3,1),(7,1),(17,1)] (PN 1423 3 [(2,1),(3,2),(79,1)] (PN 1409 3 [(2,7),(11,1)] PL PL) (PN 1427 2 [(2,1),(23,1),(31,1)] PL PL)) (PN 1447 3 [(2,1),(3,1),(241,1)] (PN 1433 3 [(2,3),(179,1)] PL PL) (PN 1451 2 [(2,1),(5,2),(29,1)] PL PL))) (PN 1511 11 [(2,1),(5,1),(151,1)] (PN 1483 2 [(2,1),(3,1),(13,1),(19,1)] (PN 1459 3 [(2,1),(3,6)] PL PL) (PN 1489 14 [(2,4),(3,1),(31,1)] PL PL)) (PN 1601 3 [(2,6),(5,2)] (PN 1531 2 [(2,1),(3,2),(5,1),(17,1)] PL PL) (PN 1613 3 [(2,2),(13,1),(31,1)] PL PL)))))) (PN 2351 13 [(2,1),(5,2),(47,1)] (PN 2003 5 [(2,1),(7,1),(11,1),(13,1)] (PN 1811 6 [(2,1),(5,1),(181,1)] (PN 1697 3 [(2,5),(53,1)] (PN 1667 2 [(2,1),(7,2),(17,1)] (PN 1663 3 [(2,1),(3,1),(277,1)] PL PL) (PN 1693 2 [(2,2),(3,2),(47,1)] PL PL)) (PN 1721 3 [(2,3),(5,1),(43,1)] (PN 1699 3 [(2,1),(3,1),(283,1)] PL PL) (PN 1723 3 [(2,1),(3,1),(7,1),(41,1)] PL PL))) (PN 1907 2 [(2,1),(953,1)] (PN 1871 14 [(2,1),(5,1),(11,1),(17,1)] (PN 1847 5 [(2,1),(13,1),(71,1)] PL PL) (PN 1901 2 [(2,2),(5,2),(19,1)] PL PL)) (PN 1931 2 [(2,1),(5,1),(193,1)] (PN 1913 3 [(2,3),(239,1)] PL PL) (PN 1979 2 [(2,1),(23,1),(43,1)] PL PL)))) (PN 2179 7 [(2,1),(3,2),(11,2)] (PN 2129 3 [(2,4),(7,1),(19,1)] (PN 2029 2 [(2,2),(3,1),(13,2)] (PN 2011 3 [(2,1),(3,1),(5,1),(67,1)] PL PL) (PN 2063 5 [(2,1),(1031,1)] PL PL)) (PN 2153 3 [(2,3),(269,1)] (PN 2137 10 [(2,3),(3,1),(89,1)] PL PL) (PN 2161 23 [(2,4),(3,3),(5,1)] PL PL))) (PN 2239 3 [(2,1),(3,1),(373,1)] (PN 2213 2 [(2,2),(7,1),(79,1)] (PN 2203 5 [(2,1),(3,1),(367,1)] PL PL) (PN 2221 2 [(2,2),(3,1),(5,1),(37,1)] PL PL)) (PN 2281 7 [(2,3),(3,1),(5,1),(19,1)] (PN 2267 2 [(2,1),(11,1),(103,1)] PL PL) (PN 2297 5 [(2,3),(7,1),(41,1)] PL PL))))) (PN 2833 5 [(2,4),(3,1),(59,1)] (PN 2677 2 [(2,2),(3,1),(223,1)] (PN 2459 2 [(2,1),(1229,1)] (PN 2437 2 [(2,2),(3,1),(7,1),(29,1)] (PN 2383 5 [(2,1),(3,1),(397,1)] PL PL) (PN 2447 5 [(2,1),(1223,1)] PL PL)) (PN 2531 2 [(2,1),(5,1),(11,1),(23,1)] (PN 2477 2 [(2,2),(619,1)] PL PL) (PN 2633 3 [(2,3),(7,1),(47,1)] PL PL))) (PN 2731 3 [(2,1),(3,1),(5,1),(7,1),(13,1)] (PN 2689 19 [(2,7),(3,1),(7,1)] (PN 2683 2 [(2,1),(3,2),(149,1)] PL PL) (PN 2729 3 [(2,3),(11,1),(31,1)] PL PL)) (PN 2767 3 [(2,1),(3,1),(461,1)] (PN 2749 6 [(2,2),(3,1),(229,1)] PL PL) (PN 2801 3 [(2,4),(5,2),(7,1)] PL PL)))) (PN 3083 2 [(2,1),(23,1),(67,1)] (PN 2903 5 [(2,1),(1451,1)] (PN 2887 5 [(2,1),(3,1),(13,1),(37,1)] (PN 2837 2 [(2,2),(709,1)] PL PL) (PN 2897 3 [(2,4),(181,1)] PL PL)) (PN 3001 14 [(2,3),(3,1),(5,3)] (PN 2939 2 [(2,1),(13,1),(113,1)] PL PL) (PN 3041 3 [(2,5),(5,1),(19,1)] PL PL))) (PN 3251 6 [(2,1),(5,3),(13,1)] (PN 3187 2 [(2,1),(3,3),(59,1)] (PN 3121 7 [(2,4),(3,1),(5,1),(13,1)] PL PL) (PN 3209 3 [(2,3),(401,1)] PL PL)) (PN 3307 2 [(2,1),(3,1),(19,1),(29,1)] (PN 3253 2 [(2,2),(3,1),(271,1)] PL PL) (PN 3413 2 [(2,2),(853,1)] PL PL)))))))

def primeT2 : PrimeTree :=
  (PN 8629 6 [(2,2),(3,1),(719,1)] (PN 5189 2 [(2,2),(1297,1)] (PN 4243 2 [(2,1),(3,1),(7,1),(101,1)] (PN 3847 5 [(2,1),(3,1),(641,1)] (PN 3643 2 [(2,1),(3,1),(607,1)] (PN 3559 3 [(2,1),(3,1),(593,1)] (PN 3527 5 [(2,1),(41,1),(43,1)] (PN 3511 7 [(2,1),(3,3),(5,1),(13,1)] PL PL) PL) (PN 3607 5 [(2,1),(3,1),(601,1)] PL PL)) (PN 3803 2 [(2,1),(1901,1)] (PN 3701 2 [(2,2),(5,2),(37,1)] PL PL) (PN 3833 3 [(2,3),(479,1)] PL PL))) (PN 4001 3 [(2,5),(5,3)] (PN 3863 5 [(2,1),(1931,1)] (PN 3851 2 [(2,1),(5,2),(7,1),(11,1)] PL PL) (PN 3877 2 [(2,2),(3,1),(17,1),(19,1)] PL PL)) (PN 4127 5 [(2,1),(2063,1)] (PN 4007 5 [(2,1),(2003,1)] PL PL) (PN 4201 11 [(2,3),(3,1),(5,2),(7,1)] PL PL)))) (PN 4729 17 [(2,3),(3,1),(197,1)] (PN 4561 11 [(2,4),(3,1),(5,1),(19,1)] (PN 4297 5 [(2,3),(3,1),(179,1)] (PN 4259 2 [(2,1),(2129,1)] PL PL) (PN 4337 3 [(2,4),(271,1)] PL PL)) (PN 4651 3 [(2,1),(3,1),(5,2),(31,1)] (PN 4567 3 [(2,1),(3,1),(761,1)] PL PL) (PN 4703 5 [(2,1),(2351,1)] PL PL))) (PN 4931 6 [(2,1),(5,1),(17,1),(29,1)] (PN 4783 6 [(2,1),(3,1),(797,1)] (PN 4733 5 [(2,2),(7,1),(13,2)] PL PL) (PN 4813 2 [(2,2),(3,1),(401,1)] PL PL)) (PN 5081 3 [(2,3),(5,1),(127,1)] (PN 4933 2 [(2,2),(3,2),(137,1)] PL PL) (PN 5171 2 [(2,1),(5,1),(11,1),(47,1)] PL PL))))) (PN 6947 2 [(2,1),(23,1),(151,1)] (PN 5879 11 [(2,1),(2939,1)] (PN 5573 2 [(2,2),(7,1),(199,1)] (PN 5273 3 [(2,3),(659,1)] (PN 5237 3 [(2,2),(7,1),(11,1),(17,1)] PL PL) (PN 5557 2 [(2,2),(3,1),(463,1)] PL PL)) (PN 5749 2 [(2,2),(3,1),(479,1)] (PN 5683 2 [(2,1),(3,1),(947,1)] PL PL) (PN 5783 7 [(2,1),(7,2),(59,1)] PL PL))) (PN 6343 3 [(2,1),(3,1),(7,1),(151,1)] (PN 6089 3 [(2,3),(761,1)] (PN 6011 2 [(2,1),(5,1),(601,1)] PL PL) (PN 6113 3 [(2,5),(191,1)] PL PL)) (PN 6679 7 [(2,1),(3,2),(7,1),(53,1)] (PN 6653 2 [(2,2),(1663,1)] PL PL) (PN 6827 2 [(2,1),(3413,1)] PL PL)))) (PN 7691 2 [(2,1),(5,1),(769,1)] (PN 7351 6 [(2,1),(3,1),(5,2),(7,2)] (PN 7229 2 [(2,2),(13,1),(139,1)] (PN 7001 3 [(2,3),(5,3),(7,1)] PL PL) (PN 7331 2 [(2,1),(5,1),(733,1)] PL PL)) (PN 7639 7 [(2,1),(3,1),(19,1),(67,1)] (PN 7621 2 [(2,2),(3,1),(5,1),(127,1)] PL PL) (PN 7681 17 [(2,9),(3,1),(5,1)] PL PL))) (PN 7841 12 [(2,5),(5,1),(7,2)] (PN 7727 5 [(2,1),(3863,1)] (PN 7717 2 [(2,2),(3,1),(643,1)] PL PL) (PN 7757 2 [(2,2),(7,1),(277,1)] PL PL)) (PN 8599 3 [(2,1),(3,1),(1433,1)] (PN 7933 2 [(2,2),(3,1),(661,1)] PL PL) (PN 8623 3 [(2,1),(3,2),(479,1)] PL PL)))))) (PN 15937 7 [(2,6),(3,1),(83,1)] (PN 11119 3 [(2,1),(3,1),(17,1),(109,1)] (PN 9629 2 [(2,2),(29,1),(83,1)] (PN 9133 6 [(2,2),(3,1),(761,1)] (PN 9029 2 [(2,2),(37,1),(61,1)] (PN 8821 2 [(2,2),(3,2),(5,1),(7,2)] PL PL) (PN 9103 6 [(2,1),(3,1),(37,1),(41,1)] PL PL)) (PN 9467 2 [(2,1),(4733,1)] (PN 9371 2 [(2,1),(5,1),(937,1)] PL PL) (PN 9533 2 [(2,2),(2383,1)] PL PL))) (PN 10313 3 [(2,3),(1289,1)] (PN 10159 3 [(2,1),(3,1),(1693,1)] (PN 9931 10 [(2,1),(3,1),(5,1),(331,1)] PL PL) (PN 10289 3 [(2,4),(643,1)] PL PL)) (PN 10909 2 [(2,2),(3,3),(101,1)] (PN 10499 2 [(2,1),(29,1),(181,1)] PL PL) (PN 11087 5 [(2,1),(23,1),(241,1)] PL PL)))) (PN 13331 2 [(2,1),(5,1),(31,1),(43,1)] (PN 12823 3 [(2,1),(3,1),(2137,1)] (PN 12289 11 [(2,12),(3,1)] (PN 12251 2 [(2,1),(5,3),(7,2)] PL PL) (PN 12433 13 [(2,4),(3,1),(7,1),(37,1)] PL PL)) (PN 13187 2 [(2,1),(19,1),(347,1)] (PN 12923 2 [(2,1),(7,1),(13,1),(71,1)] PL PL) (PN 13219 3 [(2,1),(3,1),(2203,1)] PL PL))) (PN 14449 22 [(2,4),(3,1),(7,1),(43,1)] (PN 13921 7 [(2,5),(3,1),(5,1),(29,1)] (PN 13757 2 [(2,2),(19,1),(181,1)] PL PL) (PN 14173 2 [(2,2),(3,1),(1181,1)] PL PL)) (PN 15361 7 [(2,10),(3,1),(5,1)] (PN 15193 5 [(2,3),(3,2),(211,1)] PL PL) (PN 15737 3 [(2,3),(7,1),(281,1)] PL PL))))) (PN 20963 2 [(2,1),(47,1),(223,1)] (PN 18433 5 [(2,11),(3,2)] (PN 17299 2 [(2,1),(3,2),(31,2)] (PN 16603 2 [(2,1),(3,1),(2767,1)] (PN 16001 3 [(2,7),(5,3)] PL PL) (PN 16931 2 [(2,1),(5,1),(1693,1)] PL PL)) (PN 17609 3 [(2,3),(31,1),(71,1)] (PN 17401 11 [(2,3),(3,1),(5,2),(29,1)] PL PL) (PN 18379 3 [(2,1),(3,2),(1021,1)] PL PL))) (PN 19403 2 [(2,1),(89,1),(109,1)] (PN 19333 2 [(2,2),(3,3),(179,1)] (PN 18521 3 [(2,3),(5,1),(463,1)] PL PL) (PN 19387 2 [(2,1),(3,3),(359,1)] PL PL)) (PN 19507 2 [(2,1),(3,1),(3251,1)] (PN 19417 5 [(2,3),(3,1),(809,1)] PL PL) (PN 19751 7 [(2,1),(5,3),(79,1)] PL PL)))) (PN 24907 2 [(2,1),(3,1),(7,1),(593,1)] (PN 22157 2 [(2,2),(29,1),(191,1)] (PN 21751 3 [(2,1),(3,1),(5,3),(29,1)] (PN 21067 2 [(2,1),(3,1),(3511,1)] PL PL) (PN 21859 2 [(2,1),(3,1),(3643,1)] PL PL)) (PN 23201 3 [(2,5),(5,2),(29,1)] (PN 22619 2 [(2,1),(43,1),(263,1)] PL PL) (PN 24859 2 [(2,1),(3,2),(1381,1)] PL PL))) (PN 27361 7 [(2,5),(3,2),(5,1),(19,1)] (PN 25873 10 [(2,4),(3,1),(7,2),(11,1)] (PN 25849 7 [(2,3),(3,2),(359,1)] PL PL) (PN 25889 3 [(2,5),(809,1)] PL PL)) (PN 29131 2 [(2,1),(3,1),(5,1),(971,1)] (PN 28729 22 [(2,3),(3,3),(7,1),(19,1)] PL PL) (PN 29363 2 [(2,1),(53,1),(277,1)] PL PL)))))))

def primeT3 : PrimeTree :=
  (PN 165083 2 [(2,1),(59,1),(1399,1)] (PN 69197 2 [(2,2),(17299,1)] (PN 42499 2 [(2,1),(3,3),(787,1)] (PN 35759 11 [(2,1),(19,1),(941,1)] (PN 31601 3 [(2,4),(5,2),(79,1)] (PN 30169 7 [(2,3),(3,2),(419,1)] (PN 30097 10 [(2,4),(3,2),(11,1),(19,1)] PL PL) (PN 30187 5 [(2,1),(3,3),(13,1),(43,1)] PL PL)) (PN 32531 2 [(2,1),(5,1),(3253,1)] (PN 32059 2 [(2,1),(3,2),(13,1),(137,1)] PL PL) (PN 34673 3 [(2,4),(11,1),(197,1)] PL PL))) (PN 38767 5 [(2,1),(3,1),(7,1),(13,1),(71,1)] (PN 38197 2 [(2,2),(3,2),(1061,1)] (PN 37997 2 [(2,2),(7,1),(23,1),(59,1)] PL PL) (PN 38669 2 [(2,2),(7,1),(1381,1)] PL PL)) (PN 40627 2 [(2,1),(3,2),(37,1),(61,1)] (PN 40129 7 [(2,6),(3,1),(11,1),(19,1)] PL PL) (PN 41513 3 [(2,3),(5189,1)] PL PL)))) (PN 56431 3 [(2,1),(3,3),(5,1),(11,1),(19,1)] (PN 49739 2 [(2,1),(13,1),(1913,1)] (PN 44587 3 [(2,1),(3,2),(2477,1)] (PN 43891 3 [(2,1),(3,1),(5,1),(7,1),(11,1),(19,1)] PL PL) (PN 45377 3 [(2,6),(709,1)] PL PL)) (PN 50971 2 [(2,1),(3,1),(5,1),(1699,1)] (PN 49823 5 [(2,1),(29,1),(859,1)] PL PL) (PN 54721 11 [(2,6),(3,2),(5,1),(19,1)] PL PL))) (PN 65063 5 [(2,1),(32531,1)] (PN 60773 2 [(2,2),(15193,1)] (PN 60029 2 [(2,2),(43,1),(349,1)] PL PL) (PN 62423 5 [(2,1),(23,2),(59,1)] PL PL)) (PN 67289 3 [(2,3),(13,1),(647,1)] (PN 65837 2 [(2,2),(109,1),(151,1)] PL PL) (PN 68699 2 [(2,1),(7,2),(701,1)] PL PL))))) (PN 98317 6 [(2,2),(3,2),(2731,1)] (PN 77687 5 [(2,1),(7,1),(31,1),(179,1)] (PN 77347 3 [(2,1),(3,2),(4297,1)] (PN 73189 2 [(2,2),(3,2),(19,1),(107,1)] (PN 72307 3 [(2,1),(3,3),(13,1),(103,1)] PL PL) (PN 75323 2 [(2,1),(13,1),(2897,1)] PL PL)) (PN 77551 6 [(2,1),(3,1),(5,2),(11,1),(47,1)] (PN 77549 2 [(2,2),(19387,1)] PL PL) (PN 77617 10 [(2,4),(3,2),(7,2),(11,1)] PL PL))) (PN 81931 3 [(2,1),(3,1),(5,1),(2731,1)] (PN 80149 6 [(2,2),(3,1),(6679,1)] (PN 79987 2 [(2,1),(3,1),(13331,1)] PL PL) (PN 81929 3 [(2,3),(7,2),(11,1),(19,1)] PL PL)) (PN 88397 2 [(2,2),(7,2),(11,1),(41,1)] (PN 83477 2 [(2,2),(41,1),(509,1)] PL PL) (PN 96179 2 [(2,1),(19,1),(2531,1)] PL PL)))) (PN 140453 2 [(2,2),(13,1),(37,1),(73,1)] (PN 117043 2 [(2,1),(3,1),(19507,1)] (PN 108041 6 [(2,3),(5,1),(37,1),(73,1)] (PN 104593 5 [(2,4),(3,1),(2179,1)] PL PL) (PN 113153 3 [(2,9),(13,1),(17,1)] PL PL)) (PN 137399 11 [(2,1),(68699,1)] (PN 124847 5 [(2,1),(62423,1)] PL PL) (PN 140009 3 [(2,3),(11,1),(37,1),(43,1)] PL PL))) (PN 158009 3 [(2,3),(19751,1)] (PN 149153 3 [(2,5),(59,1),(79,1)] (PN 143879 7 [(2,1),(7,1),(43,1),(239,1)] PL PL) (PN 156059 2 [(2,1),(7,1),(71,1),(157,1)] PL PL)) (PN 163859 2 [(2,1),(81929,1)] (PN 160883 2 [(2,1),(257,1),(313,1)] PL PL) (PN 163861 6 [(2,2),(3,1),(5,1),(2731,1)] PL PL)))))) (PN 1203887 5 [(2,1),(601943,1)] (PN 440227 2 [(2,1),(3,2),(37,1),(661,1)] (PN 288227 2 [(2,1),(211,1),(683,1)] (PN 234089 6 [(2,3),(29,1),(1009,1)] (PN 199967 5 [(2,1),(13,1),(7691,1)] (PN 173501 2 [(2,2),(5,3),(347,1)] PL PL) (PN 228793 10 [(2,3),(3,1),(9533,1)] PL PL)) (PN 276517 2 [(2,2),(3,2),(7681,1)] (PN 261017 3 [(2,3),(7,1),(59,1),(79,1)] PL PL) (PN 287291 2 [(2,1),(5,1),(28729,1)] PL PL))) (PN 335809 7 [(2,6),(3,2),(11,1),(53,1)] (PN 335171 2 [(2,1),(5,1),(11,2),(277,1)] (PN 299951 7 [(2,1),(5,2),(7,1),(857,1)] PL PL) (PN 335173 2 [(2,2),(3,1),(17,1),(31,1),(53,1)] PL PL)) (PN 351133 7 [(2,2),(3,1),(29,1),(1009,1)] (PN 345647 5 [(2,1),(7,2),(3527,1)] PL PL) (PN 368689 7 [(2,4),(3,1),(7681,1)] PL PL)))) (PN 601943 5 [(2,1),(11,1),(27361,1)] (PN 515951 7 [(2,1),(5,2),(17,1),(607,1)] (PN 475729 13 [(2,4),(3,1),(11,1),(17,1),(53,1)] (PN 471923 2 [(2,1),(11,1),(19,1),(1129,1)] PL PL) (PN 511477 2 [(2,2),(3,1),(7,1),(6089,1)] PL PL)) (PN 553901 2 [(2,2),(5,2),(29,1),(191,1)] (PN 522037 2 [(2,2),(3,2),(17,1),(853,1)] PL PL) (PN 589903 6 [(2,1),(3,1),(98317,1)] PL PL))) (PN 983173 2 [(2,2),(3,1),(81931,1)] (PN 680657 3 [(2,4),(19,1),(2239,1)] (PN 670343 5 [(2,1),(335171,1)] PL PL) (PN 802589 2 [(2,2),(283,1),(709,1)] PL PL)) (PN 1053401 6 [(2,3),(5,2),(23,1),(229,1)] (PN 1044079 7 [(2,1),(3,1),(7,1),(24859,1)] PL PL) (PN 1106069 2 [(2,2),(276517,1)] PL PL))))) (PN 2949523 2 [(2,1),(3,1),(19,1),(25873,1)] (PN 2212141 14 [(2,2),(3,1),(5,1),(7,1),(23,1),(229,1)] (PN 1685441 6 [(2,6),(5,1),(23,1),(229,1)] (PN 1474757 2 [(2,2),(368689,1)] (PN 1310899 2 [(2,1),(3,1),(43,1),(5081,1)] PL PL) (PN 1573079 7 [(2,1),(13,1),(17,1),(3559,1)] PL PL)) (PN 1872713 3 [(2,3),(234089,1)] (PN 1805827 2 [(2,1),(3,1),(11,1),(27361,1)] PL PL) (PN 1902917 2 [(2,2),(475729,1)] PL PL))) (PN 2641363 2 [(2,1),(3,1),(440227,1)] (PN 2528161 7 [(2,5),(3,1),(5,1),(23,1),(229,1)] (PN 2407771 2 [(2,1),(3,2),(5,1),(31,1),(863,1)] PL PL) (PN 2621797 5 [(2,2),(3,1),(43,1),(5081,1)] PL PL)) (PN 2809069 6 [(2,2),(3,1),(234089,1)] (PN 2765177 3 [(2,3),(345647,1)] PL PL) (PN 2949521 3 [(2,4),(5,1),(7,1),(23,1),(229,1)] PL PL)))) (PN 17697139 3 [(2,1),(3,1),(2949523,1)] (PN 11417507 2 [(2,1),(17,1),(335809,1)] (PN 5899043 2 [(2,1),(2949521,1)] (PN 3370883 2 [(2,1),(1685441,1)] PL PL) (PN 7865393 3 [(2,4),(19,1),(25873,1)] PL PL)) (PN 14157709 2 [(2,2),(3,1),(193,1),(6113,1)] (PN 11417509 2 [(2,2),(3,2),(239,1),(1327,1)] PL PL) (PN 17697133 6 [(2,2),(3,2),(19,1),(25873,1)] PL PL))) (PN 70788551 7 [(2,1),(5,2),(7,1),(41,1),(4933,1)] (PN 29495231 17 [(2,1),(5,1),(2949523,1)] (PN 19663487 5 [(2,1),(31,1),(239,1),(1327,1)] PL PL) (PN 44242843 2 [(2,1),(3,1),(7,1),(1053401,1)] PL PL)) (PN 176971387 2 [(2,1),(3,1),(29495231,1)] (PN 117980923 2 [(2,1),(3,1),(19663487,1)] PL PL) (PN 353942783 5 [(2,1),(9629,1),(18379,1)] PL PL)))))))

def primeTree : PrimeTree :=
  (PN 3457 7 [(2,7),(3,3)] (PN 821 2 [(2,2),(5,1),(41,1)] primeT0 primeT1) (PN 29569 17 [(2,7),(3,1),(7,1),(11,1)] primeT2 primeT3))

def certT0 : CertTree :=
  (CN 153 15 [(3,2),(17,1)] (CN 92 14 [(2,2),(23,1)] (CN 61 13 [(61,1)] (CN 41 12 [(41,1)] (CN 26 10 [(2,1),(13,1)] (CN 22 10 [(2,1),(11,1)] (CN 17 9 [(17,1)] (CN 11 8 [(11,1)] CL CL) CL) (CN 25 10 [(5,2)] (CN 23 11 [(23,1)] CL CL) CL)) (CN 33 11 [(3,1),(11,1)] (CN 31 11 [(31,1)] (CN 29 11 [(29,1)] CL CL) CL) (CN 35 11 [(5,1),(7,1)] (CN 34 11 [(2,1),(17,1)] CL CL) CL))) (CN 50 12 [(2,1),(5,2)] (CN 46 12 [(2,1),(23,1)] (CN 44 12 [(2,2),(11,1)] (CN 43 12 [(43,1)] CL CL) CL) (CN 49 12 [(7,2)] (CN 47 13 [(47,1)] CL CL) CL)) (CN 53 13 [(53,1)] (CN 52 12 [(2,2),(13,1)] (CN 51 12 [(3,1),(17,1)] CL CL) CL) (CN 59 14 [(59,1)] (CN 58 13 [(2,1),(29,1)] CL CL) CL)))) (CN 76 13 [(2,2),(19,1)] (CN 69 13 [(3,1),(23,1)] (CN 66 13 [(2,1),(3,1),(11,1)] (CN 65 13 [(5,1),(13,1)] (CN 62 13 [(2,1),(31,1)] CL CL) CL) (CN 68 13 [(2,2),(17,1)] (CN 67 14 [(67,1)] CL CL) CL)) (CN 73 13 [(73,1)] (CN 71 14 [(71,1)] (CN 70 13 [(2,1),(5,1),(7,1)] CL CL) CL) (CN 75 13 [(3,1),(5,2)] (CN 74 13 [(2,1),(37,1)] CL CL) CL))) (CN 85 14 [(5,1),(17,1)] (CN 79 14 [(79,1)] (CN 78 13 [(2,1),(3,1),(13,1)] (CN 77 14 [(7,1),(11,1)] CL CL) CL) (CN 83 14 [(83,1)] (CN 80 13 [(2,4),(5,1)] CL CL) CL)) (CN 88 14 [(2,3),(11,1)] (CN 87 14 [(3,1),(29,1)] (CN 86 14 [(2,1),(43,1)] CL CL) CL) (CN 91 14 [(7,1),(13,1)] (CN 89 15 [(89,1)] CL CL) CL))))) (CN 125 15 [(5,3)] (CN 105 14 [(3,1),(5,1),(7,1)] (CN 99 14 [(3,2),(11,1)] (CN 95 14 [(5,1),(19,1)] (CN 94 15 [(2,1),(47,1)] (CN 93 14 [(3,1),(31,1)] CL CL) CL) (CN 98 14 [(2,1),(7,2)] (CN 97 14 [(97,1)] CL CL) CL)) (CN 102 14 [(2,1),(3,1),(17,1)] (CN 101 15 [(101,1)] (CN 100 14 [(2,2),(5,2)] CL CL) CL) (CN 104 14 [(2,3),(13,1)] (CN 103 15 [(103,1)] CL CL) CL))) (CN 118 15 [(2,1),(59,1)] (CN 113 15 [(113,1)] (CN 107 16 [(107,1)] (CN 106 15 [(2,1),(53,1)] CL CL) CL) (CN 116 15 [(2,2),(29,1)] (CN 115 15 [(5,1),(23,1)] CL CL) CL)) (CN 122 15 [(2,1),(61,1)] (CN 121 15 [(11,2)] (CN 119 15 [(7,1),(17,1)] CL CL) CL) (CN 124 15 [(2,2),(31,1)] (CN 123 15 [(3,1),(41,1)] CL CL) CL)))) (CN 140 15 [(2,2),(5,1),(7,1)] (CN 133 15 [(7,1),(19,1)] (CN 130 15 [(2,1),(5,1),(13,1)] (CN 129 15 [(3,1),(43,1)] (CN 127 15 [(127,1)] CL CL) CL) (CN 132 15 [(2,2),(3,1),(11,1)] (CN 131 16 [(131,1)] CL CL) CL)) (CN 137 16 [(137,1)] (CN 136 15 [(2,3),(17,1)] (CN 134 16 [(2,1),(67,1)] CL CL) CL) (CN 139 16 [(139,1)] (CN 138 15 [(2,1),(3,1),(23,1)] CL CL) CL))) (CN 147 15 [(3,1),(7,2)] (CN 143 15 [(11,1),(13,1)] (CN 142 16 [(2,1),(71,1)] (CN 141 16 [(3,1),(47,1)] CL CL) CL) (CN 146 15 [(2,1),(73,1)] (CN 145 15 [(5,1),(29,1)] CL CL) CL)) (CN 150 15 [(2,1),(3,1),(5,2)] (CN 149 15 [(149,1)] (CN 148 15 [(2,2),(37,1)] CL CL) CL) (CN 152 15 [(2,3),(19,1)] (CN 151 16 [(151,1)] CL CL) CL)))))) (CN 214 17 [(2,1),(107,1)] (CN 186 16 [(2,1),(3,1),(31,1)] (CN 172 16 [(2,2),(43,1)] (CN 159 16 [(3,1),(53,1)] (CN 156 15 [(2,2),(3,1),(13,1)] (CN 155 16 [(5,1),(31,1)] (CN 154 16 [(2,1),(7,1),(11,1)] CL CL) CL) (CN 158 16 [(2,1),(79,1)] (CN 157 16 [(157,1)] CL CL) CL)) (CN 166 16 [(2,1),(83,1)] (CN 161 16 [(7,1),(23,1)] (CN 160 15 [(2,5),(5,1)] CL CL) CL) (CN 170 16 [(2,1),(5,1),(17,1)] (CN 167 16 [(167,1)] CL CL) CL))) (CN 178 16 [(2,1),(89,1)] (CN 175 16 [(5,2),(7,1)] (CN 174 16 [(2,1),(3,1),(29,1)] (CN 173 17 [(173,1)] CL CL) CL) (CN 177 16 [(3,1),(59,1)] (CN 176 16 [(2,4),(11,1)] CL CL) CL)) (CN 183 16 [(3,1),(61,1)] (CN 182 16 [(2,1),(7,1),(13,1)] (CN 179 17 [(179,1)] CL CL) CL) (CN 185 16 [(5,1),(37,1)] (CN 184 16 [(2,3),(23,1)] CL CL) CL)))) (CN 202 16 [(2,1),(101,1)] (CN 194 16 [(2,1),(97,1)] (CN 190 16 [(2,1),(5,1),(19,1)] (CN 188 16 [(2,2),(47,1)] (CN 187 16 [(11,1),(17,1)] CL CL) CL) (CN 193 16 [(193,1)] (CN 191 17 [(191,1)] CL CL) CL)) (CN 198 16 [(2,1),(3,2),(11,1)] (CN 197 17 [(197,1)] (CN 196 16 [(2,2),(7,2)] CL CL) CL) (CN 201 16 [(3,1),(67,1)] (CN 200 16 [(2,3),(5,2)] CL CL) CL))) (CN 208 16 [(2,4),(13,1)] (CN 205 17 [(5,1),(41,1)] (CN 204 16 [(2,2),(3,1),(17,1)] (CN 203 17 [(7,1),(29,1)] CL CL) CL) (CN 207 16 [(3,2),(23,1)] (CN 206 16 [(2,1),(103,1)] CL CL) CL)) (CN 211 17 [(211,1)] (CN 210 16 [(2,1),(3,1),(5,1),(7,1)] (CN 209 16 [(11,1),(19,1)] CL CL) CL) (CN 213 17 [(3,1),(71,1)] (CN 212 17 [(2,2),(53,1)] CL CL) CL))))) (CN 239 18 [(239,1)] (CN 227 17 [(227,1)] (CN 221 17 [(13,1),(17,1)] (CN 218 16 [(2,1),(109,1)] (CN 217 16 [(7,1),(31,1)] (CN 215 17 [(5,1),(43,1)] CL CL) CL) (CN 220 16 [(2,2),(5,1),(11,1)] (CN 219 16 [(3,1),(73,1)] CL CL) CL)) (CN 224 16 [(2,5),(7,1)] (CN 223 17 [(223,1)] (CN 222 16 [(2,1),(3,1),(37,1)] CL CL) CL) (CN 226 16 [(2,1),(113,1)] (CN 225 16 [(3,2),(5,2)] CL CL) CL))) (CN 233 16 [(233,1)] (CN 230 17 [(2,1),(5,1),(23,1)] (CN 229 17 [(229,1)] (CN 228 16 [(2,2),(3,1),(19,1)] CL CL) CL) (CN 232 17 [(2,3),(29,1)] (CN 231 17 [(3,1),(7,1),(11,1)] CL CL) CL)) (CN 236 16 [(2,2),(59,1)] (CN 235 17 [(5,1),(47,1)] (CN 234 16 [(2,1),(3,2),(13,1)] CL CL) CL) (CN 238 17 [(2,1),(7,1),(17,1)] (CN 237 16 [(3,1),(79,1)] CL CL) CL)))) (CN 260 17 [(2,2),(5,1),(13,1)] (CN 248 17 [(2,3),(31,1)] (CN 242 16 [(2,1),(11,2)] (CN 241 17 [(241,1)] (CN 240 16 [(2,4),(3,1),(5,1)] CL CL) CL) (CN 247 17 [(13,1),(19,1)] (CN 245 17 [(5,1),(7,2)] CL CL) CL)) (CN 255 17 [(3,1),(5,1),(17,1)] (CN 251 18 [(251,1)] (CN 250 17 [(2,1),(5,3)] CL CL) CL) (CN 259 17 [(7,1),(37,1)] (CN 258 17 [(2,1),(3,1),(43,1)] CL CL) CL))) (CN 267 17 [(3,1),(89,1)] (CN 263 19 [(263,1)] (CN 262 18 [(2,1),(131,1)] (CN 261 17 [(3,2),(29,1)] CL CL) CL) (CN 265 17 [(5,1),(53,1)] (CN 264 17 [(2,3),(3,1),(11,1)] CL CL) CL)) (CN 272 17 [(2,4),(17,1)] (CN 269 19 [(269,1)] (CN 268 18 [(2,2),(67,1)] CL CL) CL) (CN 274 18 [(2,1),(137,1)] (CN 273 17 [(3,1),(7,1),(13,1)] CL CL) CL)))))))

def certT1 : CertTree :=
  (CN 436 18 [(2,2),(109,1)] (CN 345 18 [(3,1),(5,1),(23,1)] (CN 303 17 [(3,1),(101,1)] (CN 287 18 [(7,1),(41,1)] (CN 281 17 [(281,1)] (CN 278 18 [(2,1),(139,1)] (CN 277 17 [(277,1)] (CN 276 17 [(2,2),(3,1),(23,1)] CL CL) CL) (CN 280 17 [(2,3),(5,1),(7,1)] (CN 279 17 [(3,2),(31,1)] CL CL) CL)) (CN 284 18 [(2,2),(71,1)] (CN 283 18 [(283,1)] (CN 282 17 [(2,1),(3,1),(47,1)] CL CL) CL) (CN 286 17 [(2,1),(11,1),(13,1)] (CN 285 17 [(3,1),(5,1),(19,1)] CL CL) CL))) (CN 296 17 [(2,3),(37,1)] (CN 293 17 [(293,1)] (CN 290 17 [(2,1),(5,1),(29,1)] (CN 289 17 [(17,2)] CL CL) CL) (CN 295 17 [(5,1),(59,1)] (CN 294 17 [(2,1),(3,1),(7,2)] CL CL) CL)) (CN 299 18 [(13,1),(23,1)] (CN 298 17 [(2,1),(149,1)] (CN 297 17 [(3,3),(11,1)] CL CL) CL) (CN 302 17 [(2,1),(151,1)] (CN 300 17 [(2,2),(3,1),(5,2)] CL CL) CL)))) (CN 318 18 [(2,1),(3,1),(53,1)] (CN 310 18 [(2,1),(5,1),(31,1)] (CN 307 17 [(307,1)] (CN 306 17 [(2,1),(3,2),(17,1)] (CN 305 17 [(5,1),(61,1)] CL CL) CL) (CN 309 17 [(3,1),(103,1)] (CN 308 18 [(2,2),(7,1),(11,1)] CL CL) CL)) (CN 315 17 [(3,2),(5,1),(7,1)] (CN 314 18 [(2,1),(157,1)] (CN 313 17 [(313,1)] CL CL) CL) (CN 317 19 [(317,1)] (CN 316 18 [(2,2),(79,1)] CL CL) CL))) (CN 332 18 [(2,2),(83,1)] (CN 321 17 [(3,1),(107,1)] (CN 320 17 [(2,6),(5,1)] (CN 319 19 [(11,1),(29,1)] CL CL) CL) (CN 323 18 [(17,1),(19,1)] (CN 322 18 [(2,1),(7,1),(23,1)] CL CL) CL)) (CN 339 18 [(3,1),(113,1)] (CN 337 18 [(337,1)] (CN 334 18 [(2,1),(167,1)] CL CL) CL) (CN 344 18 [(2,3),(43,1)] (CN 340 18 [(2,2),(5,1),(17,1)] CL CL) CL))))) (CN 394 18 [(2,1),(197,1)] (CN 377 19 [(13,1),(29,1)] (CN 359 18 [(359,1)] (CN 350 18 [(2,1),(5,2),(7,1)] (CN 347 20 [(347,1)] (CN 346 19 [(2,1),(173,1)] CL CL) CL) (CN 358 18 [(2,1),(179,1)] (CN 352 18 [(2,5),(11,1)] CL CL) CL)) (CN 368 18 [(2,4),(23,1)] (CN 367 18 [(367,1)] (CN 361 18 [(19,2)] CL CL) CL) (CN 376 18 [(2,3),(47,1)] (CN 372 18 [(2,2),(3,1),(31,1)] CL CL) CL))) (CN 386 18 [(2,1),(193,1)] (CN 381 18 [(3,1),(127,1)] (CN 380 18 [(2,2),(5,1),(19,1)] (CN 379 18 [(379,1)] CL CL) CL) (CN 383 18 [(383,1)] (CN 382 19 [(2,1),(191,1)] CL CL) CL)) (CN 389 19 [(389,1)] (CN 388 18 [(2,2),(97,1)] (CN 387 18 [(3,2),(43,1)] CL CL) CL) (CN 393 19 [(3,1),(131,1)] (CN 392 18 [(2,3),(7,2)] CL CL) CL)))) (CN 417 18 [(3,1),(139,1)] (CN 410 18 [(2,1),(5,1),(41,1)] (CN 402 18 [(2,1),(3,1),(67,1)] (CN 401 19 [(401,1)] (CN 400 18 [(2,4),(5,2)] CL CL) CL) (CN 406 18 [(2,1),(7,1),(29,1)] (CN 404 18 [(2,2),(101,1)] CL CL) CL)) (CN 413 19 [(7,1),(59,1)] (CN 412 18 [(2,2),(103,1)] (CN 411 19 [(3,1),(137,1)] CL CL) CL) (CN 415 18 [(5,1),(83,1)] (CN 414 18 [(2,1),(3,2),(23,1)] CL CL) CL))) (CN 424 19 [(2,3),(53,1)] (CN 420 18 [(2,2),(3,1),(5,1),(7,1)] (CN 419 19 [(419,1)] (CN 418 18 [(2,1),(11,1),(19,1)] CL CL) CL) (CN 423 18 [(3,2),(47,1)] (CN 421 18 [(421,1)] CL CL) CL)) (CN 430 18 [(2,1),(5,1),(43,1)] (CN 426 18 [(2,1),(3,1),(71,1)] (CN 425 18 [(5,2),(17,1)] CL CL) CL) (CN 435 18 [(3,1),(5,1),(29,1)] (CN 431 19 [(431,1)] CL CL) CL)))))) (CN 525 19 [(3,1),(5,2),(7,1)] (CN 469 18 [(7,1),(67,1)] (CN 456 18 [(2,3),(3,1),(19,1)] (CN 445 18 [(5,1),(89,1)] (CN 441 18 [(3,2),(7,2)] (CN 440 18 [(2,3),(5,1),(11,1)] (CN 437 19 [(19,1),(23,1)] CL CL) CL) (CN 444 18 [(2,2),(3,1),(37,1)] (CN 442 19 [(2,1),(13,1),(17,1)] CL CL) CL)) (CN 453 18 [(3,1),(151,1)] (CN 451 18 [(11,1),(41,1)] (CN 449 18 [(449,1)] CL CL) CL) (CN 455 19 [(5,1),(7,1),(13,1)] (CN 454 18 [(2,1),(227,1)] CL CL) CL))) (CN 462 19 [(2,1),(3,1),(7,1),(11,1)] (CN 459 18 [(3,3),(17,1)] (CN 458 19 [(2,1),(229,1)] (CN 457 18 [(457,1)] CL CL) CL) (CN 461 18 [(461,1)] (CN 460 19 [(2,2),(5,1),(23,1)] CL CL) CL)) (CN 465 19 [(3,1),(5,1),(31,1)] (CN 464 18 [(2,4),(29,1)] (CN 463 19 [(463,1)] CL CL) CL) (CN 467 18 [(467,1)] (CN 466 18 [(2,1),(233,1)] CL CL) CL)))) (CN 481 18 [(13,1),(37,1)] (CN 475 19 [(5,2),(19,1)] (CN 472 18 [(2,3),(59,1)] (CN 471 18 [(3,1),(157,1)] (CN 470 19 [(2,1),(5,1),(47,1)] CL CL) CL) (CN 474 18 [(2,1),(3,1),(79,1)] (CN 473 18 [(11,1),(43,1)] CL CL) CL)) (CN 478 20 [(2,1),(239,1)] (CN 477 19 [(3,2),(53,1)] (CN 476 18 [(2,2),(7,1),(17,1)] CL CL) CL) (CN 480 18 [(2,5),(3,1),(5,1)] (CN 479 21 [(479,1)] CL CL) CL))) (CN 496 19 [(2,4),(31,1)] (CN 484 18 [(2,2),(11,2)] (CN 483 19 [(3,1),(7,1),(23,1)] (CN 482 19 [(2,1),(241,1)] CL CL) CL) (CN 491 19 [(491,1)] (CN 485 18 [(5,1),(97,1)] CL CL) CL)) (CN 517 19 [(11,1),(47,1)] (CN 510 19 [(2,1),(3,1),(5,1),(17,1)] (CN 501 19 [(3,1),(167,1)] CL CL) CL) (CN 523 19 [(523,1)] (CN 522 19 [(2,1),(3,2),(29,1)] CL CL) CL))))) (CN 573 20 [(3,1),(191,1)] (CN 548 20 [(2,2),(137,1)] (CN 536 20 [(2,3),(67,1)] (CN 530 19 [(2,1),(5,1),(53,1)] (CN 528 19 [(2,4),(3,1),(11,1)] (CN 526 20 [(2,1),(263,1)] CL CL) CL) (CN 535 19 [(5,1),(107,1)] (CN 534 19 [(2,1),(3,1),(89,1)] CL CL) CL)) (CN 539 20 [(7,2),(11,1)] (CN 538 21 [(2,1),(269,1)] (CN 537 20 [(3,1),(179,1)] CL CL) CL) (CN 547 19 [(547,1)] (CN 544 19 [(2,5),(17,1)] CL CL) CL))) (CN 563 20 [(563,1)] (CN 552 19 [(2,3),(3,1),(23,1)] (CN 551 20 [(19,1),(29,1)] (CN 550 19 [(2,1),(5,2),(11,1)] CL CL) CL) (CN 562 19 [(2,1),(281,1)] (CN 558 19 [(2,1),(3,2),(31,1)] CL CL) CL)) (CN 566 20 [(2,1),(283,1)] (CN 565 19 [(5,1),(113,1)] (CN 564 19 [(2,2),(3,1),(47,1)] CL CL) CL) (CN 572 19 [(2,2),(11,1),(13,1)] (CN 570 19 [(2,1),(3,1),(5,1),(19,1)] CL CL) CL)))) (CN 594 19 [(2,1),(3,3),(11,1)] (CN 581 20 [(7,1),(83,1)] (CN 577 19 [(577,1)] (CN 575 20 [(5,2),(23,1)] (CN 574 19 [(2,1),(7,1),(41,1)] CL CL) CL) (CN 580 19 [(2,2),(5,1),(29,1)] (CN 579 19 [(3,1),(193,1)] CL CL) CL)) (CN 588 19 [(2,2),(3,1),(7,2)] (CN 587 20 [(587,1)] (CN 586 19 [(2,1),(293,1)] CL CL) CL) (CN 593 19 [(593,1)] (CN 592 19 [(2,4),(37,1)] CL CL) CL))) (CN 607 19 [(607,1)] (CN 600 19 [(2,3),(3,1),(5,2)] (CN 599 19 [(599,1)] (CN 595 20 [(5,1),(7,1),(17,1)] CL CL) CL) (CN 604 19 [(2,2),(151,1)] (CN 601 19 [(601,1)] CL CL) CL)) (CN 612 19 [(2,2),(3,2),(17,1)] (CN 610 19 [(2,1),(5,1),(61,1)] (CN 609 19 [(3,1),(7,1),(29,1)] CL CL) CL) (CN 615 19 [(3,1),(5,1),(41,1)] CL CL)))))))

def certT2 : CertTree :=
  (CN 825 20 [(3,1),(5,2),(11,1)] (CN 696 19 [(2,3),(3,1),(29,1)] (CN 665 19 [(5,1),(7,1),(19,1)] (CN 643 19 [(643,1)] (CN 633 20 [(3,1),(211,1)] (CN 628 19 [(2,2),(157,1)] (CN 627 19 [(3,1),(11,1),(19,1)] (CN 625 19 [(5,4)] CL CL) CL) (CN 632 19 [(2,3),(79,1)] (CN 629 19 [(17,1),(37,1)] CL CL) CL)) (CN 636 20 [(2,2),(3,1),(53,1)] (CN 635 19 [(5,1),(127,1)] (CN 634 21 [(2,1),(317,1)] CL CL) CL) (CN 640 19 [(2,7),(5,1)] (CN 637 19 [(7,2),(13,1)] CL CL) CL))) (CN 655 19 [(5,1),(131,1)] (CN 647 20 [(647,1)] (CN 646 19 [(2,1),(17,1),(19,1)] (CN 644 20 [(2,2),(7,1),(23,1)] CL CL) CL) (CN 653 20 [(653,1)] (CN 652 19 [(2,2),(163,1)] CL CL) CL)) (CN 662 19 [(2,1),(331,1)] (CN 661 19 [(661,1)] (CN 659 19 [(659,1)] CL CL) CL) (CN 664 19 [(2,3),(83,1)] (CN 663 20 [(3,1),(13,1),(17,1)] CL CL) CL)))) (CN 684 19 [(2,2),(3,2),(19,1)] (CN 674 19 [(2,1),(337,1)] (CN 668 19 [(2,2),(167,1)] (CN 667 20 [(23,1),(29,1)] (CN 666 19 [(2,1),(3,2),(37,1)] CL CL) CL) (CN 671 20 [(11,1),(61,1)] (CN 670 19 [(2,1),(5,1),(67,1)] CL CL) CL)) (CN 680 19 [(2,3),(5,1),(17,1)] (CN 679 19 [(7,1),(97,1)] (CN 677 19 [(677,1)] CL CL) CL) (CN 683 19 [(683,1)] (CN 682 19 [(2,1),(11,1),(31,1)] CL CL) CL))) (CN 690 20 [(2,1),(3,1),(5,1),(23,1)] (CN 687 20 [(3,1),(229,1)] (CN 686 19 [(2,1),(7,3)] (CN 685 20 [(5,1),(137,1)] CL CL) CL) (CN 689 21 [(13,1),(53,1)] (CN 688 20 [(2,4),(43,1)] CL CL) CL)) (CN 693 20 [(3,2),(7,1),(11,1)] (CN 692 21 [(2,2),(173,1)] (CN 691 20 [(691,1)] CL CL) CL) (CN 695 21 [(5,1),(139,1)] (CN 694 21 [(2,1),(347,1)] CL CL) CL))))) (CN 744 20 [(2,3),(3,1),(31,1)] (CN 715 19 [(5,1),(11,1),(13,1)] (CN 706 19 [(2,1),(353,1)] (CN 702 19 [(2,1),(3,3),(13,1)] (CN 700 20 [(2,2),(5,2),(7,1)] (CN 699 19 [(3,1),(233,1)] CL CL) CL) (CN 705 20 [(3,1),(5,1),(47,1)] (CN 704 19 [(2,6),(11,1)] CL CL) CL)) (CN 709 19 [(709,1)] (CN 708 19 [(2,2),(3,1),(59,1)] (CN 707 20 [(7,1),(101,1)] CL CL) CL) (CN 713 20 [(23,1),(31,1)] (CN 712 19 [(2,3),(89,1)] CL CL) CL))) (CN 724 19 [(2,2),(181,1)] (CN 718 20 [(2,1),(359,1)] (CN 717 21 [(3,1),(239,1)] (CN 716 20 [(2,2),(179,1)] CL CL) CL) (CN 722 19 [(2,1),(19,2)] (CN 719 19 [(719,1)] CL CL) CL)) (CN 736 20 [(2,5),(23,1)] (CN 727 19 [(727,1)] (CN 725 20 [(5,2),(29,1)] CL CL) CL) (CN 741 20 [(3,1),(13,1),(19,1)] (CN 737 21 [(11,1),(67,1)] CL CL) CL)))) (CN 778 21 [(2,1),(389,1)] (CN 763 20 [(7,1),(109,1)] (CN 754 21 [(2,1),(13,1),(29,1)] (CN 753 21 [(3,1),(251,1)] (CN 752 20 [(2,4),(47,1)] CL CL) CL) (CN 761 21 [(761,1)] (CN 760 20 [(2,3),(5,1),(19,1)] CL CL) CL)) (CN 774 20 [(2,1),(3,2),(43,1)] (CN 772 20 [(2,2),(193,1)] (CN 764 20 [(2,2),(191,1)] CL CL) CL) (CN 777 20 [(3,1),(7,1),(37,1)] (CN 775 21 [(5,2),(31,1)] CL CL) CL))) (CN 803 21 [(11,1),(73,1)] (CN 787 20 [(787,1)] (CN 784 20 [(2,4),(7,2)] (CN 783 20 [(3,3),(29,1)] CL CL) CL) (CN 802 21 [(2,1),(401,1)] (CN 801 20 [(3,2),(89,1)] CL CL) CL)) (CN 808 20 [(2,3),(101,1)] (CN 805 21 [(5,1),(7,1),(23,1)] (CN 804 20 [(2,2),(3,1),(67,1)] CL CL) CL) (CN 822 21 [(2,1),(3,1),(137,1)] (CN 821 20 [(821,1)] CL CL) CL)))))) (CN 949 20 [(13,1),(73,1)] (CN 898 20 [(2,1),(449,1)] (CN 853 21 [(853,1)] (CN 845 20 [(5,1),(13,2)] (CN 828 20 [(2,2),(3,2),(23,1)] (CN 827 22 [(827,1)] (CN 826 21 [(2,1),(7,1),(59,1)] CL CL) CL) (CN 836 20 [(2,2),(11,1),(19,1)] (CN 829 21 [(829,1)] CL CL) CL)) (CN 849 21 [(3,1),(283,1)] (CN 848 20 [(2,4),(53,1)] (CN 847 20 [(7,1),(11,2)] CL CL) CL) (CN 852 20 [(2,2),(3,1),(71,1)] (CN 850 20 [(2,1),(5,2),(17,1)] CL CL) CL))) (CN 875 20 [(5,3),(7,1)] (CN 863 22 [(863,1)] (CN 862 21 [(2,1),(431,1)] (CN 861 20 [(3,1),(7,1),(41,1)] CL CL) CL) (CN 872 20 [(2,3),(109,1)] (CN 870 20 [(2,1),(3,1),(5,1),(29,1)] CL CL) CL)) (CN 884 20 [(2,2),(13,1),(17,1)] (CN 881 21 [(881,1)] (CN 880 20 [(2,4),(5,1),(11,1)] CL CL) CL) (CN 893 20 [(19,1),(47,1)] (CN 888 20 [(2,3),(3,1),(37,1)] CL CL) CL)))) (CN 924 21 [(2,2),(3,1),(7,1),(11,1)] (CN 915 20 [(3,1),(5,1),(61,1)] (CN 909 20 [(3,2),(101,1)] (CN 906 20 [(2,1),(3,1),(151,1)] (CN 901 20 [(17,1),(53,1)] CL CL) CL) (CN 911 22 [(911,1)] (CN 910 21 [(2,1),(5,1),(7,1),(13,1)] CL CL) CL)) (CN 919 20 [(919,1)] (CN 917 22 [(7,1),(131,1)] (CN 916 21 [(2,2),(229,1)] CL CL) CL) (CN 923 20 [(13,1),(71,1)] (CN 920 21 [(2,3),(5,1),(23,1)] CL CL) CL))) (CN 931 20 [(7,2),(19,1)] (CN 927 20 [(3,2),(103,1)] (CN 926 20 [(2,1),(463,1)] (CN 925 20 [(5,2),(37,1)] CL CL) CL) (CN 930 20 [(2,1),(3,1),(5,1),(31,1)] (CN 928 20 [(2,5),(29,1)] CL CL) CL)) (CN 940 20 [(2,2),(5,1),(47,1)] (CN 937 20 [(937,1)] (CN 932 20 [(2,2),(233,1)] CL CL) CL) (CN 944 20 [(2,4),(59,1)] (CN 942 20 [(2,1),(3,1),(157,1)] CL CL) CL))))) (CN 1074 21 [(2,1),(3,1),(179,1)] (CN 966 20 [(2,1),(3,1),(7,1),(23,1)] (CN 956 22 [(2,2),(239,1)] (CN 953 20 [(953,1)] (CN 951 22 [(3,1),(317,1)] (CN 950 21 [(2,1),(5,2),(19,1)] CL CL) CL) (CN 955 21 [(5,1),(191,1)] (CN 954 21 [(2,1),(3,2),(53,1)] CL CL) CL)) (CN 960 20 [(2,6),(3,1),(5,1)] (CN 958 23 [(2,1),(479,1)] (CN 957 22 [(3,1),(11,1),(29,1)] CL CL) CL) (CN 965 21 [(5,1),(193,1)] (CN 964 20 [(2,2),(241,1)] CL CL) CL))) (CN 1020 21 [(2,2),(3,1),(5,1),(17,1)] (CN 979 21 [(11,1),(89,1)] (CN 969 21 [(3,1),(17,1),(19,1)] (CN 968 20 [(2,3),(11,2)] CL CL) CL) (CN 1003 22 [(17,1),(59,1)] (CN 1002 21 [(2,1),(3,1),(167,1)] CL CL) CL)) (CN 1034 21 [(2,1),(11,1),(47,1)] (CN 1025 21 [(5,2),(41,1)] (CN 1021 22 [(1021,1)] CL CL) CL) (CN 1061 22 [(1061,1)] (CN 1060 21 [(2,2),(5,1),(53,1)] CL CL) CL)))) (CN 1132 22 [(2,2),(283,1)] (CN 1096 21 [(2,3),(137,1)] (CN 1077 21 [(3,1),(359,1)] (CN 1076 23 [(2,2),(269,1)] (CN 1075 22 [(5,2),(43,1)] CL CL) CL) (CN 1085 21 [(5,1),(7,1),(31,1)] (CN 1078 22 [(2,1),(7,2),(11,1)] CL CL) CL)) (CN 1126 21 [(2,1),(563,1)] (CN 1105 21 [(5,1),(13,1),(17,1)] (CN 1102 21 [(2,1),(19,1),(29,1)] CL CL) CL) (CN 1131 21 [(3,1),(13,1),(29,1)] (CN 1128 21 [(2,3),(3,1),(47,1)] CL CL) CL))) (CN 1150 22 [(2,1),(5,2),(23,1)] (CN 1144 21 [(2,3),(11,1),(13,1)] (CN 1140 21 [(2,2),(3,1),(5,1),(19,1)] (CN 1137 21 [(3,1),(379,1)] CL CL) CL) (CN 1149 21 [(3,1),(383,1)] (CN 1145 22 [(5,1),(229,1)] CL CL) CL)) (CN 1161 21 [(3,3),(43,1)] (CN 1160 21 [(2,3),(5,1),(29,1)] (CN 1159 21 [(19,1),(61,1)] CL CL) CL) (CN 1162 22 [(2,1),(7,1),(83,1)] CL CL)))))))

def certT3 : CertTree :=
  (CN 1566 22 [(2,1),(3,3),(29,1)] (CN 1370 21 [(2,1),(5,1),(137,1)] (CN 1273 21 [(19,1),(67,1)] (CN 1220 21 [(2,2),(5,1),(61,1)] (CN 1189 21 [(29,1),(41,1)] (CN 1175 21 [(5,2),(47,1)] (CN 1174 21 [(2,1),(587,1)] (CN 1165 21 [(5,1),(233,1)] CL CL) CL) (CN 1184 21 [(2,5),(37,1)] (CN 1176 21 [(2,3),(3,1),(7,2)] CL CL) CL)) (CN 1208 21 [(2,3),(151,1)] (CN 1203 22 [(3,1),(401,1)] (CN 1202 21 [(2,1),(601,1)] CL CL) CL) (CN 1219 22 [(23,1),(53,1)] (CN 1218 21 [(2,1),(3,1),(7,1),(29,1)] CL CL) CL))) (CN 1254 21 [(2,1),(3,1),(11,1),(19,1)] (CN 1232 22 [(2,4),(7,1),(11,1)] (CN 1231 21 [(1231,1)] (CN 1225 21 [(5,2),(7,2)] CL CL) CL) (CN 1250 21 [(2,1),(5,4)] (CN 1233 22 [(3,2),(137,1)] CL CL) CL)) (CN 1268 22 [(2,2),(317,1)] (CN 1267 21 [(7,1),(181,1)] (CN 1259 21 [(1259,1)] CL CL) CL) (CN 1272 22 [(2,3),(3,1),(53,1)] (CN 1271 21 [(31,1),(41,1)] CL CL) CL)))) (CN 1326 22 [(2,1),(3,1),(13,1),(17,1)] (CN 1293 22 [(3,1),(431,1)] (CN 1280 21 [(2,8),(5,1)] (CN 1279 21 [(1279,1)] (CN 1275 21 [(3,1),(5,2),(17,1)] CL CL) CL) (CN 1292 21 [(2,2),(17,1),(19,1)] (CN 1288 21 [(2,3),(7,1),(23,1)] CL CL) CL)) (CN 1319 21 [(1319,1)] (CN 1315 21 [(5,1),(263,1)] (CN 1305 21 [(3,2),(5,1),(29,1)] CL CL) CL) (CN 1325 21 [(5,2),(53,1)] (CN 1322 21 [(2,1),(661,1)] CL CL) CL))) (CN 1342 21 [(2,1),(11,1),(61,1)] (CN 1330 21 [(2,1),(5,1),(7,1),(19,1)] (CN 1328 21 [(2,4),(83,1)] (CN 1327 23 [(1327,1)] CL CL) CL) (CN 1334 22 [(2,1),(23,1),(29,1)] (CN 1333 21 [(31,1),(43,1)] CL CL) CL)) (CN 1364 21 [(2,2),(11,1),(31,1)] (CN 1361 21 [(1361,1)] (CN 1353 21 [(3,1),(11,1),(41,1)] CL CL) CL) (CN 1366 21 [(2,1),(683,1)] (CN 1365 21 [(3,1),(5,1),(7,1),(13,1)] CL CL) CL))))) (CN 1432 21 [(2,3),(179,1)] (CN 1390 23 [(2,1),(5,1),(139,1)] (CN 1383 21 [(3,1),(461,1)] (CN 1379 21 [(7,1),(197,1)] (CN 1375 22 [(5,3),(11,1)] (CN 1374 21 [(2,1),(3,1),(229,1)] CL CL) CL) (CN 1381 23 [(1381,1)] (CN 1380 22 [(2,2),(3,1),(5,1),(23,1)] CL CL) CL)) (CN 1387 22 [(19,1),(73,1)] (CN 1386 21 [(2,1),(3,2),(7,1),(11,1)] (CN 1384 22 [(2,3),(173,1)] CL CL) CL) (CN 1389 22 [(3,1),(463,1)] (CN 1388 23 [(2,2),(347,1)] CL CL) CL))) (CN 1409 21 [(1409,1)] (CN 1395 21 [(3,2),(5,1),(31,1)] (CN 1392 21 [(2,4),(3,1),(29,1)] (CN 1391 24 [(13,1),(107,1)] CL CL) CL) (CN 1408 21 [(2,7),(11,1)] (CN 1400 21 [(2,3),(5,2),(7,1)] CL CL) CL)) (CN 1421 21 [(7,2),(29,1)] (CN 1418 21 [(2,1),(709,1)] (CN 1410 22 [(2,1),(3,1),(5,1),(47,1)] CL CL) CL) (CN 1431 21 [(3,3),(53,1)] (CN 1426 21 [(2,1),(23,1),(31,1)] CL CL) CL)))) (CN 1463 22 [(7,1),(11,1),(19,1)] (CN 1438 21 [(2,1),(719,1)] (CN 1435 23 [(5,1),(7,1),(41,1)] (CN 1434 23 [(2,1),(3,1),(239,1)] (CN 1433 22 [(1433,1)] CL CL) CL) (CN 1437 22 [(3,1),(479,1)] (CN 1436 22 [(2,2),(359,1)] CL CL) CL)) (CN 1449 21 [(3,2),(7,1),(23,1)] (CN 1447 21 [(1447,1)] (CN 1443 21 [(3,1),(13,1),(37,1)] CL CL) CL) (CN 1453 21 [(1453,1)] (CN 1450 22 [(2,1),(5,2),(29,1)] CL CL) CL))) (CN 1508 23 [(2,2),(13,1),(29,1)] (CN 1488 22 [(2,4),(3,1),(31,1)] (CN 1474 23 [(2,1),(11,1),(67,1)] (CN 1473 22 [(3,1),(491,1)] CL CL) CL) (CN 1507 22 [(11,1),(137,1)] (CN 1489 23 [(1489,1)] CL CL) CL)) (CN 1531 22 [(1531,1)] (CN 1528 22 [(2,3),(191,1)] (CN 1522 22 [(2,1),(761,1)] CL CL) CL) (CN 1551 22 [(3,1),(11,1),(47,1)] (CN 1550 22 [(2,1),(5,2),(31,1)] CL CL) CL)))))) (CN 1900 22 [(2,2),(5,2),(19,1)] (CN 1724 23 [(2,2),(431,1)] (CN 1652 22 [(2,2),(7,1),(59,1)] (CN 1610 22 [(2,1),(5,1),(7,1),(23,1)] (CN 1602 22 [(2,1),(3,2),(89,1)] (CN 1601 22 [(1601,1)] (CN 1591 22 [(37,1),(43,1)] CL CL) CL) (CN 1604 22 [(2,2),(401,1)] (CN 1603 23 [(7,1),(229,1)] CL CL) CL)) (CN 1617 23 [(3,1),(7,2),(11,1)] (CN 1616 22 [(2,4),(101,1)] (CN 1611 22 [(3,2),(179,1)] CL CL) CL) (CN 1644 23 [(2,2),(3,1),(137,1)] (CN 1643 22 [(31,1),(53,1)] CL CL) CL))) (CN 1697 22 [(1697,1)] (CN 1657 22 [(1657,1)] (CN 1654 24 [(2,1),(827,1)] (CN 1653 23 [(3,1),(19,1),(29,1)] CL CL) CL) (CN 1672 22 [(2,3),(11,1),(19,1)] (CN 1667 22 [(1667,1)] CL CL) CL)) (CN 1705 22 [(5,1),(11,1),(31,1)] (CN 1700 22 [(2,2),(5,2),(17,1)] (CN 1698 23 [(2,1),(3,1),(283,1)] CL CL) CL) (CN 1723 22 [(1723,1)] (CN 1706 23 [(2,1),(853,1)] CL CL) CL)))) (CN 1832 22 [(2,3),(229,1)] (CN 1776 22 [(2,4),(3,1),(37,1)] (CN 1740 22 [(2,2),(3,1),(5,1),(29,1)] (CN 1735 22 [(5,1),(347,1)] (CN 1726 22 [(2,1),(863,1)] CL CL) CL) (CN 1769 22 [(29,1),(61,1)] (CN 1750 22 [(2,1),(5,3),(7,1)] CL CL) CL)) (CN 1796 22 [(2,2),(449,1)] (CN 1781 22 [(13,1),(137,1)] (CN 1779 22 [(3,1),(593,1)] CL CL) CL) (CN 1812 22 [(2,2),(3,1),(151,1)] (CN 1802 22 [(2,1),(17,1),(53,1)] CL CL) CL))) (CN 1875 22 [(3,1),(5,4)] (CN 1847 22 [(1847,1)] (CN 1841 22 [(7,1),(263,1)] (CN 1838 22 [(2,1),(919,1)] CL CL) CL) (CN 1862 22 [(2,1),(7,2),(19,1)] (CN 1848 23 [(2,3),(3,1),(7,1),(11,1)] CL CL) CL)) (CN 1885 23 [(5,1),(13,1),(29,1)] (CN 1884 22 [(2,2),(3,1),(157,1)] (CN 1881 22 [(3,2),(11,1),(19,1)] CL CL) CL) (CN 1898 22 [(2,1),(13,1),(73,1)] (CN 1887 22 [(3,1),(17,1),(37,1)] CL CL) CL))))) (CN 2018 22 [(2,1),(1009,1)] (CN 1965 22 [(3,1),(5,1),(131,1)] (CN 1910 22 [(2,1),(5,1),(191,1)] (CN 1903 25 [(11,1),(173,1)] (CN 1902 24 [(2,1),(3,1),(317,1)] (CN 1901 23 [(1901,1)] CL CL) CL) (CN 1908 23 [(2,2),(3,2),(53,1)] (CN 1907 22 [(1907,1)] CL CL) CL)) (CN 1920 22 [(2,7),(3,1),(5,1)] (CN 1916 23 [(2,2),(479,1)] (CN 1915 22 [(5,1),(383,1)] CL CL) CL) (CN 1960 22 [(2,3),(5,1),(7,2)] (CN 1939 22 [(7,1),(277,1)] CL CL) CL))) (CN 1995 22 [(3,1),(5,1),(7,1),(19,1)] (CN 1979 23 [(1979,1)] (CN 1978 22 [(2,1),(23,1),(43,1)] (CN 1975 22 [(5,2),(79,1)] CL CL) CL) (CN 1990 22 [(2,1),(5,1),(199,1)] (CN 1983 22 [(3,1),(661,1)] CL CL) CL)) (CN 2004 22 [(2,2),(3,1),(167,1)] (CN 2001 23 [(3,1),(23,1),(29,1)] (CN 2000 22 [(2,4),(5,3)] CL CL) CL) (CN 2006 24 [(2,1),(17,1),(59,1)] (CN 2005 23 [(5,1),(401,1)] CL CL) CL)))) (CN 2090 22 [(2,1),(5,1),(11,1),(19,1)] (CN 2047 22 [(23,1),(89,1)] (CN 2040 22 [(2,3),(3,1),(5,1),(17,1)] (CN 2038 22 [(2,1),(1019,1)] (CN 2037 22 [(3,1),(7,1),(97,1)] CL CL) CL) (CN 2042 24 [(2,1),(1021,1)] (CN 2041 23 [(13,1),(157,1)] CL CL) CL)) (CN 2070 22 [(2,1),(3,2),(5,1),(23,1)] (CN 2068 22 [(2,2),(11,1),(47,1)] (CN 2048 22 [(2,11)] CL CL) CL) (CN 2075 22 [(5,2),(83,1)] (CN 2071 23 [(19,1),(109,1)] CL CL) CL))) (CN 2122 24 [(2,1),(1061,1)] (CN 2108 22 [(2,2),(17,1),(31,1)] (CN 2106 22 [(2,1),(3,4),(13,1)] (CN 2100 22 [(2,2),(3,1),(5,2),(7,1)] CL CL) CL) (CN 2121 23 [(3,1),(7,1),(101,1)] (CN 2120 22 [(2,3),(5,1),(53,1)] CL CL) CL)) (CN 2137 22 [(2137,1)] (CN 2125 23 [(5,3),(17,1)] (CN 2124 22 [(2,2),(3,2),(59,1)] CL CL) CL) (CN 2138 22 [(2,1),(1069,1)] CL CL)))))))

def certT4 : CertTree :=
  (CN 2801 23 [(2801,1)] (CN 2544 23 [(2,4),(3,1),(53,1)] (CN 2325 24 [(3,1),(5,2),(31,1)] (CN 2223 23 [(3,2),(13,1),(19,1)] (CN 2155 23 [(5,1),(431,1)] (CN 2151 24 [(3,2),(239,1)] (CN 2150 23 [(2,1),(5,2),(43,1)] (CN 2149 22 [(7,1),(307,1)] CL CL) CL) (CN 2154 23 [(2,1),(3,1),(359,1)] (CN 2153 22 [(2153,1)] CL CL) CL)) (CN 2175 22 [(3,1),(5,2),(29,1)] (CN 2157 22 [(3,1),(719,1)] (CN 2156 24 [(2,2),(7,2),(11,1)] CL CL) CL) (CN 2183 22 [(37,1),(59,1)] (CN 2181 22 [(3,1),(727,1)] CL CL) CL))) (CN 2297 23 [(2297,1)] (CN 2280 23 [(2,3),(3,1),(5,1),(19,1)] (CN 2257 24 [(37,1),(61,1)] (CN 2256 23 [(2,4),(3,1),(47,1)] CL CL) CL) (CN 2290 23 [(2,1),(5,1),(229,1)] (CN 2281 24 [(2281,1)] CL CL) CL)) (CN 2318 23 [(2,1),(19,1),(61,1)] (CN 2315 23 [(5,1),(463,1)] (CN 2300 23 [(2,2),(5,2),(23,1)] CL CL) CL) (CN 2324 23 [(2,2),(7,1),(83,1)] (CN 2320 23 [(2,4),(5,1),(29,1)] CL CL) CL)))) (CN 2415 23 [(3,1),(5,1),(7,1),(23,1)] (CN 2361 23 [(3,1),(787,1)] (CN 2349 23 [(3,4),(29,1)] (CN 2330 23 [(2,1),(5,1),(233,1)] (CN 2326 25 [(2,1),(1163,1)] CL CL) CL) (CN 2352 23 [(2,4),(3,1),(7,2)] (CN 2350 23 [(2,1),(5,2),(47,1)] CL CL) CL)) (CN 2405 23 [(5,1),(13,1),(37,1)] (CN 2395 23 [(5,1),(479,1)] (CN 2387 23 [(7,1),(11,1),(31,1)] CL CL) CL) (CN 2407 25 [(29,1),(83,1)] (CN 2406 24 [(2,1),(3,1),(401,1)] CL CL) CL))) (CN 2500 23 [(2,2),(5,4)] (CN 2465 23 [(5,1),(17,1),(29,1)] (CN 2464 23 [(2,5),(7,1),(11,1)] (CN 2437 23 [(2437,1)] CL CL) CL) (CN 2477 23 [(2477,1)] (CN 2466 24 [(2,1),(3,2),(137,1)] CL CL) CL)) (CN 2535 23 [(3,1),(5,1),(13,2)] (CN 2508 23 [(2,2),(3,1),(11,1),(19,1)] (CN 2501 23 [(41,1),(61,1)] CL CL) CL) (CN 2537 25 [(43,1),(59,1)] (CN 2536 24 [(2,3),(317,1)] CL CL) CL))))) (CN 2689 23 [(2689,1)] (CN 2589 23 [(3,1),(863,1)] (CN 2560 23 [(2,9),(5,1)] (CN 2550 23 [(2,1),(3,1),(5,2),(17,1)] (CN 2547 24 [(3,2),(283,1)] (CN 2546 23 [(2,1),(19,1),(67,1)] CL CL) CL) (CN 2559 24 [(3,1),(853,1)] (CN 2558 23 [(2,1),(1279,1)] CL CL) CL)) (CN 2585 24 [(5,1),(11,1),(47,1)] (CN 2584 23 [(2,3),(17,1),(19,1)] (CN 2576 23 [(2,4),(7,1),(23,1)] CL CL) CL) (CN 2587 23 [(13,1),(199,1)] (CN 2586 24 [(2,1),(3,1),(431,1)] CL CL) CL))) (CN 2652 23 [(2,2),(3,1),(13,1),(17,1)] (CN 2638 23 [(2,1),(1319,1)] (CN 2633 23 [(2633,1)] (CN 2625 23 [(3,1),(5,3),(7,1)] CL CL) CL) (CN 2643 23 [(3,1),(881,1)] (CN 2639 24 [(7,1),(13,1),(29,1)] CL CL) CL)) (CN 2656 23 [(2,5),(83,1)] (CN 2654 25 [(2,1),(1327,1)] (CN 2653 24 [(7,1),(379,1)] CL CL) CL) (CN 2683 23 [(2683,1)] (CN 2668 23 [(2,2),(23,1),(29,1)] CL CL) CL)))) (CN 2757 23 [(3,1),(919,1)] (CN 2733 24 [(3,1),(911,1)] (CN 2730 23 [(2,1),(3,1),(5,1),(7,1),(13,1)] (CN 2703 23 [(3,1),(17,1),(53,1)] (CN 2701 23 [(37,1),(73,1)] CL CL) CL) (CN 2732 23 [(2,2),(683,1)] (CN 2731 24 [(2731,1)] CL CL) CL)) (CN 2749 23 [(2749,1)] (CN 2748 23 [(2,2),(3,1),(229,1)] (CN 2740 23 [(2,2),(5,1),(137,1)] CL CL) CL) (CN 2751 25 [(3,1),(7,1),(131,1)] (CN 2750 24 [(2,1),(5,3),(11,1)] CL CL) CL))) (CN 2776 24 [(2,3),(347,1)] (CN 2762 25 [(2,1),(1381,1)] (CN 2761 24 [(11,1),(251,1)] (CN 2760 23 [(2,3),(3,1),(5,1),(23,1)] CL CL) CL) (CN 2775 23 [(3,1),(5,2),(37,1)] (CN 2772 23 [(2,2),(3,2),(7,1),(11,1)] CL CL) CL)) (CN 2782 24 [(2,1),(13,1),(107,1)] (CN 2781 23 [(3,3),(103,1)] (CN 2778 23 [(2,1),(3,1),(463,1)] CL CL) CL) (CN 2793 23 [(3,1),(7,2),(19,1)] (CN 2784 23 [(2,5),(3,1),(29,1)] CL CL) CL)))))) (CN 3396 25 [(2,2),(3,1),(283,1)] (CN 3062 24 [(2,1),(1531,1)] (CN 2874 23 [(2,1),(3,1),(479,1)] (CN 2847 23 [(3,1),(13,1),(73,1)] (CN 2833 23 [(2833,1)] (CN 2820 23 [(2,2),(3,1),(5,1),(47,1)] (CN 2809 23 [(53,2)] CL CL) CL) (CN 2837 23 [(2837,1)] (CN 2836 23 [(2,2),(709,1)] CL CL) CL)) (CN 2868 24 [(2,2),(3,1),(239,1)] (CN 2867 23 [(47,1),(61,1)] (CN 2862 23 [(2,1),(3,3),(53,1)] CL CL) CL) (CN 2872 23 [(2,3),(359,1)] (CN 2870 23 [(2,1),(5,1),(7,1),(41,1)] CL CL) CL))) (CN 2906 23 [(2,1),(1453,1)] (CN 2897 23 [(2897,1)] (CN 2895 24 [(3,1),(5,1),(193,1)] (CN 2894 23 [(2,1),(1447,1)] CL CL) CL) (CN 2900 24 [(2,2),(5,2),(29,1)] (CN 2899 23 [(13,1),(223,1)] CL CL) CL)) (CN 2947 24 [(7,1),(421,1)] (CN 2926 24 [(2,1),(7,1),(11,1),(19,1)] (CN 2911 23 [(41,1),(71,1)] CL CL) CL) (CN 3056 24 [(2,4),(191,1)] (CN 2948 25 [(2,2),(11,1),(67,1)] CL CL) CL)))) (CN 3231 24 [(3,2),(359,1)] (CN 3183 25 [(3,1),(1061,1)] (CN 3107 24 [(13,1),(239,1)] (CN 3102 24 [(2,1),(3,1),(11,1),(47,1)] (CN 3063 25 [(3,1),(1021,1)] CL CL) CL) (CN 3182 24 [(2,1),(37,1),(43,1)] (CN 3113 24 [(11,1),(283,1)] CL CL) CL)) (CN 3209 25 [(3209,1)] (CN 3208 24 [(2,3),(401,1)] (CN 3206 24 [(2,1),(7,1),(229,1)] CL CL) CL) (CN 3222 24 [(2,1),(3,2),(179,1)] (CN 3220 24 [(2,2),(5,1),(7,1),(23,1)] CL CL) CL))) (CN 3308 26 [(2,2),(827,1)] (CN 3286 24 [(2,1),(31,1),(53,1)] (CN 3234 25 [(2,1),(3,1),(7,2),(11,1)] (CN 3233 24 [(53,1),(61,1)] CL CL) CL) (CN 3307 25 [(3307,1)] (CN 3306 24 [(2,1),(3,1),(19,1),(29,1)] CL CL) CL)) (CN 3344 24 [(2,4),(11,1),(19,1)] (CN 3335 25 [(5,1),(23,1),(29,1)] (CN 3334 24 [(2,1),(1667,1)] CL CL) CL) (CN 3395 24 [(5,1),(7,1),(97,1)] (CN 3353 24 [(7,1),(479,1)] CL CL) CL))))) (CN 3750 24 [(2,1),(3,1),(5,4)] (CN 3553 25 [(11,1),(17,1),(19,1)] (CN 3511 24 [(3511,1)] (CN 3435 24 [(3,1),(5,1),(229,1)] (CN 3412 25 [(2,2),(853,1)] (CN 3411 24 [(3,2),(379,1)] CL CL) CL) (CN 3480 24 [(2,3),(3,1),(5,1),(29,1)] (CN 3457 24 [(3457,1)] CL CL) CL)) (CN 3538 24 [(2,1),(29,1),(61,1)] (CN 3527 24 [(3527,1)] (CN 3525 24 [(3,1),(5,2),(47,1)] CL CL) CL) (CN 3552 24 [(2,5),(3,1),(37,1)] (CN 3551 24 [(53,1),(67,1)] CL CL) CL))) (CN 3624 24 [(2,3),(3,1),(151,1)] (CN 3592 24 [(2,3),(449,1)] (CN 3567 24 [(3,1),(29,1),(41,1)] (CN 3559 24 [(3559,1)] CL CL) CL) (CN 3607 24 [(3607,1)] (CN 3604 24 [(2,2),(17,1),(53,1)] CL CL) CL)) (CN 3676 24 [(2,2),(919,1)] (CN 3664 24 [(2,4),(229,1)] (CN 3625 25 [(5,3),(29,1)] CL CL) CL) (CN 3696 25 [(2,4),(3,1),(7,1),(11,1)] (CN 3695 24 [(5,1),(739,1)] CL CL) CL)))) (CN 3833 25 [(3833,1)] (CN 3806 27 [(2,1),(11,1),(173,1)] (CN 3803 24 [(3803,1)] (CN 3762 24 [(2,1),(3,2),(11,1),(19,1)] (CN 3757 24 [(13,1),(17,2)] CL CL) CL) (CN 3805 26 [(5,1),(761,1)] (CN 3804 25 [(2,2),(3,1),(317,1)] CL CL) CL)) (CN 3817 26 [(11,1),(347,1)] (CN 3816 25 [(2,3),(3,2),(53,1)] (CN 3815 24 [(5,1),(7,1),(109,1)] CL CL) CL) (CN 3832 24 [(2,3),(479,1)] (CN 3820 24 [(2,2),(5,1),(191,1)] CL CL) CL))) (CN 3879 25 [(3,2),(431,1)] (CN 3863 24 [(3863,1)] (CN 3851 24 [(3851,1)] (CN 3840 24 [(2,8),(3,1),(5,1)] CL CL) CL) (CN 3878 24 [(2,1),(7,1),(277,1)] (CN 3877 24 [(3877,1)] CL CL) CL)) (CN 3950 24 [(2,1),(5,2),(79,1)] (CN 3925 24 [(5,2),(157,1)] (CN 3920 24 [(2,4),(5,1),(7,2)] CL CL) CL) (CN 3966 24 [(2,1),(3,1),(661,1)] (CN 3958 24 [(2,1),(1979,1)] CL CL) CL)))))))

def certT5 : CertTree :=
  (CN 5308 26 [(2,2),(1327,1)] (CN 4651 26 [(4651,1)] (CN 4249 24 [(7,1),(607,1)] (CN 4096 24 [(2,12)] (CN 4036 24 [(2,2),(1009,1)] (CN 4001 24 [(4001,1)] (CN 3990 24 [(2,1),(3,1),(5,1),(7,1),(19,1)] (CN 3981 25 [(3,1),(1327,1)] CL CL) CL) (CN 4007 24 [(4007,1)] (CN 4002 25 [(2,1),(3,1),(23,1),(29,1)] CL CL) CL)) (CN 4076 24 [(2,2),(1019,1)] (CN 4075 24 [(5,2),(163,1)] (CN 4059 24 [(3,2),(11,1),(41,1)] CL CL) CL) (CN 4084 25 [(2,2),(1021,1)] (CN 4083 24 [(3,1),(1361,1)] CL CL) CL))) (CN 4151 25 [(7,1),(593,1)] (CN 4142 25 [(2,1),(19,1),(109,1)] (CN 4141 24 [(41,1),(101,1)] (CN 4127 24 [(4127,1)] CL CL) CL) (CN 4150 24 [(2,1),(5,2),(83,1)] (CN 4143 26 [(3,1),(1381,1)] CL CL) CL)) (CN 4201 24 [(4201,1)] (CN 4200 24 [(2,3),(3,1),(5,2),(7,1)] (CN 4180 24 [(2,2),(5,1),(11,1),(19,1)] CL CL) CL) (CN 4244 25 [(2,2),(1061,1)] (CN 4243 24 [(4243,1)] CL CL) CL)))) (CN 4315 25 [(5,1),(863,1)] (CN 4308 25 [(2,2),(3,1),(359,1)] (CN 4279 25 [(11,1),(389,1)] (CN 4278 24 [(2,1),(3,1),(23,1),(31,1)] (CN 4250 25 [(2,1),(5,3),(17,1)] CL CL) CL) (CN 4307 24 [(59,1),(73,1)] (CN 4297 24 [(4297,1)] CL CL) CL)) (CN 4311 25 [(3,2),(479,1)] (CN 4310 24 [(2,1),(5,1),(431,1)] (CN 4309 24 [(31,1),(139,1)] CL CL) CL) (CN 4314 24 [(2,1),(3,1),(719,1)] (CN 4312 26 [(2,3),(7,2),(11,1)] CL CL) CL))) (CN 4580 25 [(2,2),(5,1),(229,1)] (CN 4389 25 [(3,1),(7,1),(11,1),(19,1)] (CN 4350 24 [(2,1),(3,1),(5,2),(29,1)] (CN 4337 24 [(4337,1)] CL CL) CL) (CN 4562 25 [(2,1),(2281,1)] (CN 4561 25 [(4561,1)] CL CL) CL)) (CN 4630 25 [(2,1),(5,1),(463,1)] (CN 4600 25 [(2,3),(5,2),(23,1)] (CN 4594 25 [(2,1),(2297,1)] CL CL) CL) (CN 4650 25 [(2,1),(3,1),(5,2),(31,1)] (CN 4640 25 [(2,5),(5,1),(29,1)] CL CL) CL))))) (CN 5016 25 [(2,3),(3,1),(11,1),(19,1)] (CN 4812 25 [(2,2),(3,1),(401,1)] (CN 4699 26 [(37,1),(127,1)] (CN 4660 25 [(2,2),(5,1),(233,1)] (CN 4655 25 [(5,1),(7,2),(19,1)] (CN 4652 27 [(2,2),(1163,1)] CL CL) CL) (CN 4698 25 [(2,1),(3,4),(29,1)] (CN 4661 26 [(59,1),(79,1)] CL CL) CL)) (CN 4783 25 [(4783,1)] (CN 4774 25 [(2,1),(7,1),(11,1),(31,1)] (CN 4703 25 [(4703,1)] CL CL) CL) (CN 4809 25 [(3,1),(7,1),(229,1)] (CN 4790 25 [(2,1),(5,1),(479,1)] CL CL) CL))) (CN 4929 25 [(3,1),(31,1),(53,1)] (CN 4830 25 [(2,1),(3,1),(5,1),(7,1),(23,1)] (CN 4814 27 [(2,1),(29,1),(83,1)] (CN 4813 26 [(4813,1)] CL CL) CL) (CN 4851 25 [(3,2),(7,2),(11,1)] (CN 4833 25 [(3,3),(179,1)] CL CL) CL)) (CN 4933 27 [(4933,1)] (CN 4932 26 [(2,2),(3,2),(137,1)] (CN 4931 25 [(4931,1)] CL CL) CL) (CN 5002 25 [(2,1),(41,1),(61,1)] (CN 4961 25 [(11,2),(41,1)] CL CL) CL)))) (CN 5172 26 [(2,2),(3,1),(431,1)] (CN 5117 25 [(7,1),(17,1),(43,1)] (CN 5093 25 [(11,1),(463,1)] (CN 5089 25 [(7,1),(727,1)] (CN 5081 25 [(5081,1)] CL CL) CL) (CN 5100 25 [(2,2),(3,1),(5,2),(17,1)] (CN 5094 26 [(2,1),(3,2),(283,1)] CL CL) CL)) (CN 5169 25 [(3,1),(1723,1)] (CN 5152 25 [(2,5),(7,1),(23,1)] (CN 5118 26 [(2,1),(3,1),(853,1)] CL CL) CL) (CN 5171 25 [(5171,1)] (CN 5170 26 [(2,1),(5,1),(11,1),(47,1)] CL CL) CL))) (CN 5250 25 [(2,1),(3,1),(5,3),(7,1)] (CN 5189 25 [(5189,1)] (CN 5178 25 [(2,1),(3,1),(863,1)] (CN 5174 25 [(2,1),(13,1),(199,1)] CL CL) CL) (CN 5237 25 [(5237,1)] (CN 5205 25 [(3,1),(5,1),(347,1)] CL CL) CL)) (CN 5267 26 [(23,1),(229,1)] (CN 5266 25 [(2,1),(2633,1)] (CN 5251 26 [(59,1),(89,1)] CL CL) CL) (CN 5307 25 [(3,1),(29,1),(61,1)] (CN 5273 25 [(5273,1)] CL CL) CL)))))) (CN 6114 25 [(2,1),(3,1),(1019,1)] (CN 5795 26 [(5,1),(19,1),(61,1)] (CN 5544 25 [(2,3),(3,2),(7,1),(11,1)] (CN 5461 25 [(43,1),(127,1)] (CN 5353 25 [(53,1),(101,1)] (CN 5343 25 [(3,1),(13,1),(137,1)] (CN 5312 25 [(2,6),(83,1)] CL CL) CL) (CN 5406 25 [(2,1),(3,1),(17,1),(53,1)] (CN 5402 25 [(2,1),(37,1),(73,1)] CL CL) CL)) (CN 5514 25 [(2,1),(3,1),(919,1)] (CN 5496 25 [(2,3),(3,1),(229,1)] (CN 5462 26 [(2,1),(2731,1)] CL CL) CL) (CN 5524 26 [(2,2),(1381,1)] (CN 5523 25 [(3,1),(7,1),(263,1)] CL CL) CL))) (CN 5694 25 [(2,1),(3,1),(13,1),(73,1)] (CN 5645 25 [(5,1),(1129,1)] (CN 5586 25 [(2,1),(3,1),(7,2),(19,1)] (CN 5573 25 [(5573,1)] CL CL) CL) (CN 5683 25 [(5683,1)] (CN 5674 25 [(2,1),(2837,1)] CL CL) CL)) (CN 5749 25 [(5749,1)] (CN 5725 26 [(5,2),(229,1)] (CN 5724 25 [(2,2),(3,3),(53,1)] CL CL) CL) (CN 5794 25 [(2,1),(2897,1)] (CN 5755 25 [(5,1),(1151,1)] CL CL) CL)))) (CN 5945 26 [(5,1),(29,1),(41,1)] (CN 5896 26 [(2,3),(11,1),(67,1)] (CN 5822 25 [(2,1),(41,1),(71,1)] (CN 5812 25 [(2,2),(1453,1)] (CN 5800 25 [(2,3),(5,2),(29,1)] CL CL) CL) (CN 5895 25 [(3,2),(5,1),(131,1)] (CN 5852 25 [(2,2),(7,1),(11,1),(19,1)] CL CL) CL)) (CN 5936 25 [(2,4),(7,1),(53,1)] (CN 5932 25 [(2,2),(1483,1)] (CN 5899 25 [(17,1),(347,1)] CL CL) CL) (CN 5944 25 [(2,3),(743,1)] (CN 5937 26 [(3,1),(1979,1)] CL CL) CL))) (CN 6044 25 [(2,2),(1511,1)] (CN 6003 26 [(3,2),(23,1),(29,1)] (CN 6002 25 [(2,1),(3001,1)] (CN 5949 25 [(3,2),(661,1)] CL CL) CL) (CN 6041 25 [(7,1),(863,1)] (CN 6011 25 [(6011,1)] CL CL) CL)) (CN 6111 25 [(3,2),(7,1),(97,1)] (CN 6089 26 [(6089,1)] (CN 6088 25 [(2,3),(761,1)] CL CL) CL) (CN 6113 27 [(6113,1)] (CN 6112 26 [(2,5),(191,1)] CL CL) CL))))) (CN 6411 25 [(3,1),(2137,1)] (CN 6242 25 [(2,1),(3121,1)] (CN 6204 25 [(2,2),(3,1),(11,1),(47,1)] (CN 6126 27 [(2,1),(3,1),(1021,1)] (CN 6125 26 [(5,3),(7,2)] (CN 6124 25 [(2,2),(1531,1)] CL CL) CL) (CN 6166 25 [(2,1),(3083,1)] (CN 6157 25 [(47,1),(131,1)] CL CL) CL)) (CN 6225 25 [(3,1),(5,2),(83,1)] (CN 6214 26 [(2,1),(13,1),(239,1)] (CN 6213 25 [(3,1),(19,1),(109,1)] CL CL) CL) (CN 6227 27 [(13,1),(479,1)] (CN 6226 26 [(2,1),(11,1),(283,1)] CL CL) CL))) (CN 6364 25 [(2,2),(37,1),(43,1)] (CN 6319 26 [(71,1),(89,1)] (CN 6318 25 [(2,1),(3,5),(13,1)] (CN 6314 25 [(2,1),(7,1),(11,1),(41,1)] CL CL) CL) (CN 6340 25 [(2,2),(5,1),(317,1)] (CN 6324 25 [(2,2),(3,1),(17,1),(31,1)] CL CL) CL)) (CN 6374 25 [(2,1),(3187,1)] (CN 6366 27 [(2,1),(3,1),(1061,1)] (CN 6365 26 [(5,1),(19,1),(67,1)] CL CL) CL) (CN 6377 25 [(7,1),(911,1)] (CN 6375 26 [(3,1),(5,3),(17,1)] CL CL) CL)))) (CN 6467 26 [(29,1),(223,1)] (CN 6439 25 [(47,1),(137,1)] (CN 6417 26 [(3,2),(23,1),(31,1)] (CN 6416 25 [(2,4),(401,1)] (CN 6412 26 [(2,2),(7,1),(229,1)] CL CL) CL) (CN 6419 28 [(7,2),(131,1)] (CN 6418 27 [(2,1),(3209,1)] CL CL) CL)) (CN 6461 25 [(7,1),(13,1),(71,1)] (CN 6447 25 [(3,1),(7,1),(307,1)] (CN 6440 26 [(2,3),(5,1),(7,1),(23,1)] CL CL) CL) (CN 6466 25 [(2,1),(53,1),(61,1)] (CN 6462 26 [(2,1),(3,2),(359,1)] CL CL) CL))) (CN 6643 26 [(7,1),(13,1),(73,1)] (CN 6502 25 [(2,1),(3251,1)] (CN 6472 25 [(2,3),(809,1)] (CN 6468 27 [(2,2),(3,1),(7,2),(11,1)] CL CL) CL) (CN 6572 26 [(2,2),(31,1),(53,1)] (CN 6506 25 [(2,1),(3253,1)] CL CL) CL)) (CN 6679 26 [(6679,1)] (CN 6670 27 [(2,1),(5,1),(23,1),(29,1)] (CN 6669 26 [(3,3),(13,1),(19,1)] CL CL) CL) (CN 6688 26 [(2,5),(11,1),(19,1)] CL CL)))))))

def certT6 : CertTree :=
  (CN 9406 27 [(2,1),(4703,1)] (CN 8003 26 [(53,1),(151,1)] (CN 7610 27 [(2,1),(5,1),(761,1)] (CN 7250 27 [(2,1),(5,3),(29,1)] (CN 7054 26 [(2,1),(3527,1)] (CN 6945 26 [(3,1),(5,1),(463,1)] (CN 6870 26 [(2,1),(3,1),(5,1),(229,1)] (CN 6827 26 [(6827,1)] CL CL) CL) (CN 7050 26 [(2,1),(3,1),(5,2),(47,1)] (CN 6960 26 [(2,4),(3,1),(5,1),(29,1)] CL CL) CL)) (CN 7183 26 [(11,1),(653,1)] (CN 7118 26 [(2,1),(3559,1)] (CN 7083 26 [(3,2),(787,1)] CL CL) CL) (CN 7249 26 [(11,1),(659,1)] (CN 7229 26 [(7229,1)] CL CL) CL))) (CN 7409 26 [(31,1),(239,1)] (CN 7328 26 [(2,5),(229,1)] (CN 7315 26 [(5,1),(7,1),(11,1),(19,1)] (CN 7311 26 [(3,1),(2437,1)] CL CL) CL) (CN 7392 26 [(2,5),(3,1),(7,1),(11,1)] (CN 7337 26 [(11,1),(23,1),(29,1)] CL CL) CL)) (CN 7514 26 [(2,1),(13,1),(17,2)] (CN 7500 26 [(2,2),(3,1),(5,4)] (CN 7431 26 [(3,1),(2477,1)] CL CL) CL) (CN 7609 26 [(7,1),(1087,1)] (CN 7524 26 [(2,2),(3,2),(11,1),(19,1)] CL CL) CL)))) (CN 7711 26 [(11,1),(701,1)] (CN 7634 28 [(2,1),(11,1),(347,1)] (CN 7621 26 [(7621,1)] (CN 7612 29 [(2,2),(11,1),(173,1)] (CN 7611 28 [(3,1),(43,1),(59,1)] CL CL) CL) (CN 7633 27 [(17,1),(449,1)] (CN 7632 26 [(2,4),(3,2),(53,1)] CL CL) CL)) (CN 7677 26 [(3,2),(853,1)] (CN 7641 27 [(3,3),(283,1)] (CN 7640 26 [(2,3),(5,1),(191,1)] CL CL) CL) (CN 7681 27 [(7681,1)] (CN 7680 26 [(2,9),(3,1),(5,1)] CL CL) CL))) (CN 7757 26 [(7757,1)] (CN 7727 27 [(7727,1)] (CN 7726 26 [(2,1),(3863,1)] (CN 7717 26 [(7717,1)] CL CL) CL) (CN 7755 27 [(3,1),(5,1),(11,1),(47,1)] (CN 7754 26 [(2,1),(3877,1)] CL CL) CL)) (CN 7840 26 [(2,5),(5,1),(7,2)] (CN 7767 26 [(3,2),(863,1)] (CN 7758 27 [(2,1),(3,2),(431,1)] CL CL) CL) (CN 7900 26 [(2,2),(5,2),(79,1)] (CN 7841 27 [(7841,1)] CL CL) CL))))) (CN 8557 26 [(43,1),(199,1)] (CN 8285 27 [(5,1),(1657,1)] (CN 8103 26 [(3,1),(37,1),(73,1)] (CN 8015 27 [(5,1),(7,1),(229,1)] (CN 8014 26 [(2,1),(4007,1)] (CN 8004 26 [(2,2),(3,1),(23,1),(29,1)] CL CL) CL) (CN 8072 26 [(2,3),(1009,1)] (CN 8067 26 [(3,1),(2689,1)] CL CL) CL)) (CN 8193 27 [(3,1),(2731,1)] (CN 8192 26 [(2,13)] (CN 8152 26 [(2,3),(1019,1)] CL CL) CL) (CN 8284 26 [(2,2),(19,1),(109,1)] (CN 8254 26 [(2,1),(4127,1)] CL CL) CL))) (CN 8488 26 [(2,3),(1061,1)] (CN 8360 26 [(2,3),(5,1),(11,1),(19,1)] (CN 8302 26 [(2,1),(7,1),(593,1)] (CN 8286 28 [(2,1),(3,1),(1381,1)] CL CL) CL) (CN 8465 26 [(5,1),(1693,1)] (CN 8427 26 [(3,1),(53,2)] CL CL) CL)) (CN 8511 26 [(3,1),(2837,1)] (CN 8500 27 [(2,2),(5,3),(17,1)] (CN 8499 26 [(3,1),(2833,1)] CL CL) CL) (CN 8549 26 [(83,1),(103,1)] (CN 8541 26 [(3,2),(13,1),(73,1)] CL CL) CL)))) (CN 8674 26 [(2,1),(4337,1)] (CN 8616 26 [(2,3),(3,1),(359,1)] (CN 8594 26 [(2,1),(4297,1)] (CN 8587 26 [(31,1),(277,1)] (CN 8558 27 [(2,1),(11,1),(389,1)] CL CL) CL) (CN 8605 26 [(5,1),(1721,1)] (CN 8599 26 [(8599,1)] CL CL) CL)) (CN 8624 28 [(2,4),(7,2),(11,1)] (CN 8623 27 [(8623,1)] (CN 8622 26 [(2,1),(3,2),(479,1)] CL CL) CL) (CN 8630 27 [(2,1),(5,1),(863,1)] (CN 8629 26 [(8629,1)] CL CL) CL))) (CN 9188 27 [(2,2),(2297,1)] (CN 8778 27 [(2,1),(3,1),(7,1),(11,1),(19,1)] (CN 8700 26 [(2,2),(3,1),(5,2),(29,1)] (CN 8675 27 [(5,2),(347,1)] CL CL) CL) (CN 9160 27 [(2,3),(5,1),(229,1)] (CN 9103 27 [(9103,1)] CL CL) CL)) (CN 9310 27 [(2,1),(5,1),(7,2),(19,1)] (CN 9217 27 [(13,1),(709,1)] (CN 9189 28 [(3,2),(1021,1)] CL CL) CL) (CN 9322 28 [(2,1),(59,1),(79,1)] (CN 9321 27 [(3,1),(13,1),(239,1)] CL CL) CL)))))) (CN 11405 27 [(5,1),(2281,1)] (CN 10241 27 [(7,2),(11,1),(19,1)] (CN 9702 27 [(2,1),(3,2),(7,2),(11,1)] (CN 9626 27 [(2,1),(4813,1)] (CN 9566 27 [(2,1),(4783,1)] (CN 9549 28 [(3,2),(1061,1)] (CN 9548 27 [(2,2),(7,1),(11,1),(31,1)] CL CL) CL) (CN 9618 27 [(2,1),(3,1),(7,1),(229,1)] (CN 9580 27 [(2,2),(5,1),(479,1)] CL CL) CL)) (CN 9629 30 [(9629,1)] (CN 9628 29 [(2,2),(29,1),(83,1)] (CN 9627 28 [(3,1),(3209,1)] CL CL) CL) (CN 9667 28 [(7,1),(1381,1)] (CN 9666 27 [(2,1),(3,3),(179,1)] CL CL) CL))) (CN 10032 27 [(2,4),(3,1),(11,1),(19,1)] (CN 9922 27 [(2,1),(11,2),(41,1)] (CN 9911 27 [(11,1),(17,1),(53,1)] (CN 9858 27 [(2,1),(3,1),(31,1),(53,1)] CL CL) CL) (CN 10005 28 [(3,1),(5,1),(23,1),(29,1)] (CN 10004 27 [(2,2),(41,1),(61,1)] CL CL) CL)) (CN 10188 28 [(2,2),(3,2),(283,1)] (CN 10187 27 [(61,1),(167,1)] (CN 10162 27 [(2,1),(5081,1)] CL CL) CL) (CN 10236 28 [(2,2),(3,1),(853,1)] (CN 10235 27 [(5,1),(23,1),(89,1)] CL CL) CL)))) (CN 10624 27 [(2,7),(83,1)] (CN 10371 27 [(3,1),(3457,1)] (CN 10340 27 [(2,2),(5,1),(11,1),(47,1)] (CN 10319 27 [(17,1),(607,1)] (CN 10313 27 [(10313,1)] CL CL) CL) (CN 10349 28 [(79,1),(131,1)] (CN 10348 27 [(2,2),(13,1),(199,1)] CL CL) CL)) (CN 10499 27 [(10499,1)] (CN 10474 27 [(2,1),(5237,1)] (CN 10378 27 [(2,1),(5189,1)] CL CL) CL) (CN 10534 28 [(2,1),(23,1),(229,1)] (CN 10533 27 [(3,1),(3511,1)] CL CL) CL))) (CN 10875 27 [(3,1),(5,3),(29,1)] (CN 10745 27 [(5,1),(7,1),(307,1)] (CN 10701 27 [(3,2),(29,1),(41,1)] (CN 10625 28 [(5,4),(17,1)] CL CL) CL) (CN 10812 27 [(2,2),(3,1),(17,1),(53,1)] (CN 10804 27 [(2,2),(37,1),(73,1)] CL CL) CL)) (CN 11029 28 [(41,1),(269,1)] (CN 11028 27 [(2,2),(3,1),(919,1)] (CN 10924 27 [(2,2),(2731,1)] CL CL) CL) (CN 11147 28 [(71,1),(157,1)] (CN 11146 27 [(2,1),(5573,1)] CL CL) CL))))) (CN 12226 28 [(2,1),(6113,1)] (CN 11704 27 [(2,3),(7,1),(11,1),(19,1)] (CN 11521 27 [(41,1),(281,1)] (CN 11498 27 [(2,1),(5749,1)] (CN 11450 28 [(2,1),(5,2),(229,1)] (CN 11449 27 [(107,2)] CL CL) CL) (CN 11510 27 [(2,1),(5,1),(1151,1)] (CN 11499 28 [(3,1),(3833,1)] CL CL) CL)) (CN 11591 29 [(67,1),(173,1)] (CN 11590 28 [(2,1),(5,1),(19,1),(61,1)] (CN 11589 27 [(3,1),(3863,1)] CL CL) CL) (CN 11644 27 [(2,2),(41,1),(71,1)] (CN 11624 27 [(2,3),(1453,1)] CL CL) CL))) (CN 12006 28 [(2,1),(3,2),(23,1),(29,1)] (CN 11898 27 [(2,1),(3,2),(661,1)] (CN 11874 27 [(2,1),(3,1),(1979,1)] (CN 11864 27 [(2,3),(1483,1)] CL CL) CL) (CN 12005 27 [(5,1),(7,4)] (CN 11957 27 [(11,1),(1087,1)] CL CL) CL)) (CN 12177 27 [(3,3),(11,1),(41,1)] (CN 12088 27 [(2,3),(1511,1)] (CN 12022 27 [(2,1),(6011,1)] CL CL) CL) (CN 12225 27 [(3,1),(5,2),(163,1)] (CN 12178 28 [(2,1),(6089,1)] CL CL) CL)))) (CN 12453 28 [(3,1),(7,1),(593,1)] (CN 12332 27 [(2,2),(3083,1)] (CN 12251 27 [(12251,1)] (CN 12235 27 [(5,1),(2447,1)] (CN 12228 27 [(2,2),(3,1),(1019,1)] CL CL) CL) (CN 12289 27 [(12289,1)] (CN 12252 28 [(2,2),(3,1),(1021,1)] CL CL) CL)) (CN 12428 28 [(2,2),(13,1),(239,1)] (CN 12427 27 [(17,2),(43,1)] (CN 12419 27 [(11,1),(1129,1)] CL CL) CL) (CN 12452 27 [(2,2),(11,1),(283,1)] (CN 12429 29 [(3,2),(1381,1)] CL CL) CL))) (CN 12823 27 [(12823,1)] (CN 12732 28 [(2,2),(3,1),(1061,1)] (CN 12731 27 [(29,1),(439,1)] (CN 12454 29 [(2,1),(13,1),(479,1)] CL CL) CL) (CN 12750 28 [(2,1),(3,1),(5,3),(17,1)] (CN 12749 27 [(11,1),(19,1),(61,1)] CL CL) CL)) (CN 12880 27 [(2,4),(5,1),(7,1),(23,1)] (CN 12837 27 [(3,1),(11,1),(389,1)] (CN 12824 28 [(2,3),(7,1),(229,1)] CL CL) CL) (CN 12891 27 [(3,1),(4297,1)] CL CL)))))))

def certT7 : CertTree :=
  (CN 17400 28 [(2,3),(3,1),(5,2),(29,1)] (CN 15361 28 [(15361,1)] (CN 13921 29 [(13921,1)] (CN 13340 28 [(2,2),(5,1),(23,1),(29,1)] (CN 12936 29 [(2,3),(3,1),(7,2),(11,1)] (CN 12927 27 [(3,1),(31,1),(139,1)] (CN 12925 29 [(5,2),(11,1),(47,1)] (CN 12924 28 [(2,2),(3,2),(359,1)] CL CL) CL) (CN 12935 28 [(5,1),(13,1),(199,1)] (CN 12934 27 [(2,1),(29,1),(223,1)] CL CL) CL)) (CN 13012 27 [(2,2),(3253,1)] (CN 12945 28 [(3,1),(5,1),(863,1)] (CN 12944 27 [(2,4),(809,1)] CL CL) CL) (CN 13286 28 [(2,1),(7,1),(13,1),(73,1)] (CN 13167 28 [(3,2),(7,1),(11,1),(19,1)] CL CL) CL))) (CN 13655 29 [(5,1),(2731,1)] (CN 13445 28 [(5,1),(2689,1)] (CN 13376 28 [(2,6),(11,1),(19,1)] (CN 13358 28 [(2,1),(6679,1)] CL CL) CL) (CN 13654 28 [(2,1),(6827,1)] (CN 13501 28 [(23,1),(587,1)] CL CL) CL)) (CN 13890 28 [(2,1),(3,1),(5,1),(463,1)] (CN 13757 28 [(13757,1)] (CN 13740 28 [(2,2),(3,1),(5,1),(229,1)] CL CL) CL) (CN 13920 28 [(2,5),(3,1),(5,1),(29,1)] (CN 13891 29 [(29,1),(479,1)] CL CL) CL)))) (CN 15007 28 [(43,1),(349,1)] (CN 14499 28 [(3,4),(179,1)] (CN 14108 28 [(2,2),(3527,1)] (CN 14045 28 [(5,1),(53,2)] (CN 13965 28 [(3,1),(5,1),(7,2),(19,1)] CL CL) CL) (CN 14458 28 [(2,1),(7229,1)] (CN 14109 28 [(3,1),(4703,1)] CL CL) CL)) (CN 14630 28 [(2,1),(5,1),(7,1),(11,1),(19,1)] (CN 14501 30 [(17,1),(853,1)] (CN 14500 29 [(2,2),(5,3),(29,1)] CL CL) CL) (CN 14915 28 [(5,1),(19,1),(157,1)] (CN 14705 28 [(5,1),(17,1),(173,1)] CL CL) CL))) (CN 15267 28 [(3,1),(7,1),(727,1)] (CN 15223 28 [(13,1),(1171,1)] (CN 15048 28 [(2,3),(3,2),(11,1),(19,1)] (CN 15028 28 [(2,2),(13,1),(17,2)] CL CL) CL) (CN 15243 28 [(3,1),(5081,1)] (CN 15224 29 [(2,3),(11,1),(173,1)] CL CL) CL)) (CN 15281 28 [(7,1),(37,1),(59,1)] (CN 15279 28 [(3,1),(11,1),(463,1)] (CN 15268 29 [(2,2),(11,1),(347,1)] CL CL) CL) (CN 15354 28 [(2,1),(3,2),(853,1)] (CN 15282 29 [(2,1),(3,3),(283,1)] CL CL) CL))))) (CN 16459 28 [(109,1),(151,1)] (CN 15800 28 [(2,3),(5,2),(79,1)] (CN 15510 29 [(2,1),(3,1),(5,1),(11,1),(47,1)] (CN 15434 28 [(2,1),(7717,1)] (CN 15422 28 [(2,1),(11,1),(701,1)] (CN 15362 29 [(2,1),(7681,1)] CL CL) CL) (CN 15509 28 [(13,1),(1193,1)] (CN 15499 28 [(11,1),(1409,1)] CL CL) CL)) (CN 15517 30 [(59,1),(263,1)] (CN 15516 29 [(2,2),(3,2),(431,1)] (CN 15515 28 [(5,1),(29,1),(107,1)] CL CL) CL) (CN 15737 28 [(15737,1)] (CN 15567 28 [(3,1),(5189,1)] CL CL) CL))) (CN 16029 28 [(3,2),(13,1),(137,1)] (CN 15937 28 [(15937,1)] (CN 15819 28 [(3,1),(5273,1)] (CN 15801 29 [(3,1),(23,1),(229,1)] CL CL) CL) (CN 16006 28 [(2,1),(53,1),(151,1)] (CN 15943 28 [(107,1),(149,1)] CL CL) CL)) (CN 16265 28 [(5,1),(3253,1)] (CN 16206 28 [(2,1),(3,1),(37,1),(73,1)] (CN 16030 29 [(2,1),(5,1),(7,1),(229,1)] CL CL) CL) (CN 16386 29 [(2,1),(3,1),(2731,1)] (CN 16385 28 [(5,1),(29,1),(113,1)] CL CL) CL)))) (CN 17116 28 [(2,2),(11,1),(389,1)] (CN 16930 28 [(2,1),(5,1),(1693,1)] (CN 16572 29 [(2,2),(3,1),(1381,1)] (CN 16571 28 [(73,1),(227,1)] (CN 16508 28 [(2,2),(4127,1)] CL CL) CL) (CN 16720 28 [(2,4),(5,1),(11,1),(19,1)] (CN 16603 28 [(16603,1)] CL CL) CL)) (CN 17023 29 [(29,1),(587,1)] (CN 17022 28 [(2,1),(3,1),(2837,1)] (CN 16931 29 [(16931,1)] CL CL) CL) (CN 17082 28 [(2,1),(3,2),(13,1),(73,1)] (CN 17049 28 [(3,1),(5683,1)] CL CL) CL))) (CN 17233 28 [(19,1),(907,1)] (CN 17188 28 [(2,2),(4297,1)] (CN 17175 29 [(3,1),(5,2),(229,1)] (CN 17174 28 [(2,1),(31,1),(277,1)] CL CL) CL) (CN 17210 28 [(2,1),(5,1),(1721,1)] (CN 17198 28 [(2,1),(8599,1)] CL CL) CL)) (CN 17265 28 [(3,1),(5,1),(1151,1)] (CN 17248 29 [(2,5),(7,2),(11,1)] (CN 17247 28 [(3,1),(5749,1)] CL CL) CL) (CN 17363 28 [(97,1),(179,1)] (CN 17350 28 [(2,1),(5,2),(347,1)] CL CL) CL)))))) (CN 19236 29 [(2,2),(3,1),(7,1),(229,1)] (CN 18434 29 [(2,1),(13,1),(709,1)] (CN 18123 28 [(3,1),(7,1),(863,1)] (CN 17834 28 [(2,1),(37,1),(241,1)] (CN 17556 28 [(2,2),(3,1),(7,1),(11,1),(19,1)] (CN 17501 28 [(11,1),(37,1),(43,1)] (CN 17401 29 [(17401,1)] CL CL) CL) (CN 17811 29 [(3,2),(1979,1)] (CN 17810 28 [(2,1),(5,1),(13,1),(137,1)] CL CL) CL)) (CN 17912 28 [(2,3),(2239,1)] (CN 17847 28 [(3,3),(661,1)] (CN 17835 29 [(3,1),(5,1),(29,1),(41,1)] CL CL) CL) (CN 18073 28 [(11,1),(31,1),(53,1)] (CN 18058 28 [(2,1),(9029,1)] CL CL) CL))) (CN 18339 28 [(3,1),(6113,1)] (CN 18267 29 [(3,1),(6089,1)] (CN 18266 28 [(2,1),(9133,1)] (CN 18132 28 [(2,2),(3,1),(1511,1)] CL CL) CL) (CN 18320 28 [(2,4),(5,1),(229,1)] (CN 18317 28 [(13,1),(1409,1)] CL CL) CL)) (CN 18378 30 [(2,1),(3,2),(1021,1)] (CN 18377 29 [(17,1),(23,1),(47,1)] (CN 18376 28 [(2,3),(2297,1)] CL CL) CL) (CN 18433 28 [(18433,1)] (CN 18379 31 [(18379,1)] CL CL) CL)))) (CN 18907 28 [(7,1),(37,1),(73,1)] (CN 18643 29 [(103,1),(181,1)] (CN 18521 29 [(18521,1)] (CN 18520 28 [(2,3),(5,1),(463,1)] (CN 18471 28 [(3,1),(47,1),(131,1)] CL CL) CL) (CN 18642 28 [(2,1),(3,1),(13,1),(239,1)] (CN 18620 28 [(2,2),(5,1),(7,2),(19,1)] CL CL) CL)) (CN 18726 28 [(2,1),(3,1),(3121,1)] (CN 18656 28 [(2,5),(11,1),(53,1)] (CN 18644 30 [(2,2),(59,1),(79,1)] CL CL) CL) (CN 18889 28 [(13,1),(1453,1)] (CN 18727 29 [(61,1),(307,1)] CL CL) CL))) (CN 19098 30 [(2,1),(3,2),(1061,1)] (CN 19066 28 [(2,1),(9533,1)] (CN 19021 29 [(23,1),(827,1)] (CN 19020 28 [(2,2),(3,1),(5,1),(317,1)] CL CL) CL) (CN 19097 29 [(13,2),(113,1)] (CN 19096 28 [(2,3),(7,1),(11,1),(31,1)] CL CL) CL)) (CN 19131 28 [(3,1),(7,1),(911,1)] (CN 19109 28 [(97,1),(197,1)] (CN 19099 31 [(71,1),(269,1)] CL CL) CL) (CN 19235 28 [(5,1),(3847,1)] (CN 19132 29 [(2,2),(4783,1)] CL CL) CL))))) (CN 20472 29 [(2,3),(3,1),(853,1)] (CN 19403 28 [(19403,1)] (CN 19333 28 [(19333,1)] (CN 19256 30 [(2,3),(29,1),(83,1)] (CN 19255 29 [(5,1),(3851,1)] (CN 19254 28 [(2,1),(3,1),(3209,1)] CL CL) CL) (CN 19258 32 [(2,1),(9629,1)] (CN 19257 31 [(3,1),(7,2),(131,1)] CL CL) CL)) (CN 19357 28 [(13,1),(1489,1)] (CN 19341 28 [(3,2),(7,1),(307,1)] (CN 19334 29 [(2,1),(7,1),(1381,1)] CL CL) CL) (CN 19387 29 [(19387,1)] (CN 19386 28 [(2,1),(3,3),(359,1)] CL CL) CL))) (CN 19751 29 [(19751,1)] (CN 19506 28 [(2,1),(3,1),(3251,1)] (CN 19417 28 [(19417,1)] (CN 19404 29 [(2,2),(3,2),(7,2),(11,1)] CL CL) CL) (CN 19716 29 [(2,2),(3,1),(31,1),(53,1)] (CN 19507 29 [(19507,1)] CL CL) CL)) (CN 20009 29 [(11,1),(17,1),(107,1)] (CN 19929 29 [(3,1),(7,1),(13,1),(73,1)] (CN 19822 29 [(2,1),(11,1),(17,1),(53,1)] CL CL) CL) (CN 20037 29 [(3,1),(6679,1)] (CN 20010 30 [(2,1),(3,1),(5,1),(23,1),(29,1)] CL CL) CL)))) (CN 21549 29 [(3,1),(11,1),(653,1)] (CN 21068 30 [(2,2),(23,1),(229,1)] (CN 20948 29 [(2,2),(5237,1)] (CN 20626 29 [(2,1),(10313,1)] (CN 20482 29 [(2,1),(7,2),(11,1),(19,1)] CL CL) CL) (CN 21067 29 [(21067,1)] (CN 20998 29 [(2,1),(10499,1)] CL CL) CL)) (CN 21250 30 [(2,1),(5,4),(17,1)] (CN 21249 29 [(3,3),(787,1)] (CN 21245 29 [(5,1),(7,1),(607,1)] CL CL) CL) (CN 21373 29 [(11,1),(29,1),(67,1)] (CN 21311 29 [(101,1),(211,1)] CL CL) CL))) (CN 22058 30 [(2,1),(41,1),(269,1)] (CN 21751 30 [(21751,1)] (CN 21750 29 [(2,1),(3,1),(5,3),(29,1)] (CN 21687 29 [(3,1),(7229,1)] CL CL) CL) (CN 22057 29 [(7,1),(23,1),(137,1)] (CN 22011 29 [(3,1),(11,1),(23,1),(29,1)] CL CL) CL)) (CN 22294 30 [(2,1),(71,1),(157,1)] (CN 22293 29 [(3,2),(2477,1)] (CN 22069 29 [(29,1),(761,1)] CL CL) CL) (CN 22373 29 [(13,1),(1721,1)] CL CL)))))))

def certT8 : CertTree :=
  (CN 30251 30 [(13,2),(179,1)] (CN 25648 30 [(2,4),(7,1),(229,1)] (CN 24201 29 [(3,2),(2689,1)] (CN 23248 29 [(2,4),(1453,1)] (CN 23133 29 [(3,1),(11,1),(701,1)] (CN 22931 29 [(23,1),(997,1)] (CN 22900 30 [(2,2),(5,2),(229,1)] (CN 22899 29 [(3,1),(17,1),(449,1)] CL CL) CL) (CN 23043 30 [(3,1),(7681,1)] (CN 23042 29 [(2,1),(41,1),(281,1)] CL CL) CL)) (CN 23181 30 [(3,1),(7727,1)] (CN 23180 29 [(2,2),(5,1),(19,1),(61,1)] (CN 23151 29 [(3,1),(7717,1)] CL CL) CL) (CN 23201 29 [(23201,1)] (CN 23182 31 [(2,1),(67,1),(173,1)] CL CL) CL))) (CN 23914 29 [(2,1),(11,1),(1087,1)] (CN 23471 29 [(7,2),(479,1)] (CN 23301 29 [(3,3),(863,1)] (CN 23249 30 [(67,1),(347,1)] CL CL) CL) (CN 23729 30 [(61,1),(389,1)] (CN 23728 29 [(2,4),(1483,1)] CL CL) CL)) (CN 24044 29 [(2,2),(6011,1)] (CN 24012 29 [(2,2),(3,2),(23,1),(29,1)] (CN 23915 30 [(5,1),(4783,1)] CL CL) CL) (CN 24176 29 [(2,4),(1511,1)] (CN 24045 30 [(3,1),(5,1),(7,1),(229,1)] CL CL) CL)))) (CN 24856 29 [(2,3),(13,1),(239,1)] (CN 24457 30 [(37,1),(661,1)] (CN 24451 29 [(7,2),(499,1)] (CN 24356 29 [(2,2),(6089,1)] (CN 24309 29 [(3,2),(37,1),(73,1)] CL CL) CL) (CN 24456 29 [(2,3),(3,1),(1019,1)] (CN 24452 30 [(2,2),(6113,1)] CL CL) CL)) (CN 24579 30 [(3,2),(2731,1)] (CN 24578 29 [(2,1),(12289,1)] (CN 24470 29 [(2,1),(5,1),(2447,1)] CL CL) CL) (CN 24665 30 [(5,1),(4933,1)] (CN 24664 29 [(2,3),(3083,1)] CL CL) CL))) (CN 24908 31 [(2,2),(13,1),(479,1)] (CN 24859 32 [(24859,1)] (CN 24858 31 [(2,1),(3,2),(1381,1)] (CN 24857 30 [(7,1),(53,1),(67,1)] CL CL) CL) (CN 24907 30 [(24907,1)] (CN 24906 29 [(2,1),(3,1),(7,1),(593,1)] CL CL) CL)) (CN 25499 29 [(43,1),(593,1)] (CN 25465 30 [(5,1),(11,1),(463,1)] (CN 25464 29 [(2,3),(3,1),(1061,1)] CL CL) CL) (CN 25647 29 [(3,1),(83,1),(103,1)] (CN 25500 30 [(2,2),(3,1),(5,3),(17,1)] CL CL) CL))))) (CN 27480 30 [(2,3),(3,1),(5,1),(229,1)] (CN 26024 29 [(2,3),(3253,1)] (CN 25870 29 [(2,1),(5,1),(13,1),(199,1)] (CN 25848 29 [(2,3),(3,2),(359,1)] (CN 25797 29 [(3,1),(8599,1)] (CN 25782 29 [(2,1),(3,1),(4297,1)] CL CL) CL) (CN 25850 31 [(2,1),(5,2),(11,1),(47,1)] (CN 25849 30 [(25849,1)] CL CL) CL)) (CN 25873 32 [(25873,1)] (CN 25872 31 [(2,4),(3,1),(7,2),(11,1)] (CN 25871 30 [(41,1),(631,1)] CL CL) CL) (CN 25890 30 [(2,1),(3,1),(5,1),(863,1)] (CN 25889 29 [(25889,1)] CL CL) CL))) (CN 26752 30 [(2,7),(11,1),(19,1)] (CN 26335 31 [(5,1),(23,1),(229,1)] (CN 26334 30 [(2,1),(3,2),(7,1),(11,1),(19,1)] (CN 26025 30 [(3,1),(5,2),(347,1)] CL CL) CL) (CN 26749 30 [(23,1),(1163,1)] (CN 26461 30 [(47,1),(563,1)] CL CL) CL)) (CN 27309 30 [(3,1),(9103,1)] (CN 27002 30 [(2,1),(23,1),(587,1)] (CN 26753 31 [(31,1),(863,1)] CL CL) CL) (CN 27361 30 [(27361,1)] (CN 27310 31 [(2,1),(5,1),(2731,1)] CL CL) CL)))) (CN 29002 32 [(2,1),(17,1),(853,1)] (CN 27931 31 [(17,1),(31,1),(53,1)] (CN 27781 30 [(13,1),(2137,1)] (CN 27721 30 [(19,1),(1459,1)] (CN 27514 30 [(2,1),(13757,1)] CL CL) CL) (CN 27930 30 [(2,1),(3,1),(5,1),(7,2),(19,1)] (CN 27782 31 [(2,1),(29,1),(479,1)] CL CL) CL)) (CN 28415 30 [(5,1),(5683,1)] (CN 28218 30 [(2,1),(3,1),(4703,1)] (CN 28216 30 [(2,3),(3527,1)] CL CL) CL) (CN 29001 31 [(3,1),(7,1),(1381,1)] (CN 29000 30 [(2,3),(5,3),(29,1)] CL CL) CL))) (CN 30014 30 [(2,1),(43,1),(349,1)] (CN 29260 30 [(2,2),(5,1),(7,1),(11,1),(19,1)] (CN 29131 30 [(29131,1)] (CN 29107 30 [(13,1),(2239,1)] CL CL) CL) (CN 29495 30 [(5,1),(17,1),(347,1)] (CN 29261 31 [(29,1),(1009,1)] CL CL) CL)) (CN 30096 30 [(2,4),(3,2),(11,1),(19,1)] (CN 30056 30 [(2,3),(13,1),(17,2)] (CN 30015 31 [(3,2),(5,1),(23,1),(29,1)] CL CL) CL) (CN 30205 30 [(5,1),(7,1),(863,1)] (CN 30097 31 [(30097,1)] CL CL) CL)))))) (CN 35622 30 [(2,1),(3,2),(1979,1)] (CN 32627 30 [(7,1),(59,1),(79,1)] (CN 31135 31 [(5,1),(13,1),(479,1)] (CN 30724 31 [(2,2),(7681,1)] (CN 30564 31 [(2,2),(3,3),(283,1)] (CN 30563 30 [(13,1),(2351,1)] (CN 30486 30 [(2,1),(3,1),(5081,1)] CL CL) CL) (CN 30723 30 [(3,1),(7,2),(11,1),(19,1)] (CN 30565 32 [(5,1),(6113,1)] CL CL) CL)) (CN 31034 30 [(2,1),(59,1),(263,1)] (CN 31020 30 [(2,2),(3,1),(5,1),(11,1),(47,1)] (CN 30939 30 [(3,1),(10313,1)] CL CL) CL) (CN 31134 30 [(2,1),(3,1),(5189,1)] (CN 31113 30 [(3,2),(3457,1)] CL CL) CL))) (CN 32059 30 [(32059,1)] (CN 31874 30 [(2,1),(15937,1)] (CN 31602 31 [(2,1),(3,1),(23,1),(229,1)] (CN 31601 30 [(31601,1)] CL CL) CL) (CN 31967 30 [(13,1),(2459,1)] (CN 31875 31 [(3,1),(5,4),(17,1)] CL CL) CL)) (CN 32412 30 [(2,2),(3,1),(37,1),(73,1)] (CN 32235 30 [(3,1),(5,1),(7,1),(307,1)] (CN 32060 31 [(2,2),(5,1),(7,1),(229,1)] CL CL) CL) (CN 32531 31 [(32531,1)] (CN 32530 30 [(2,1),(5,1),(3253,1)] CL CL) CL)))) (CN 34497 31 [(3,2),(3833,1)] (CN 33441 31 [(3,1),(71,1),(157,1)] (CN 33016 30 [(2,3),(4127,1)] (CN 32918 30 [(2,1),(109,1),(151,1)] (CN 32772 30 [(2,2),(3,1),(2731,1)] CL CL) CL) (CN 33440 30 [(2,5),(5,1),(11,1),(19,1)] (CN 33017 31 [(137,1),(241,1)] CL CL) CL)) (CN 34349 30 [(7,2),(701,1)] (CN 34046 30 [(2,1),(29,1),(587,1)] (CN 33517 30 [(11,2),(277,1)] CL CL) CL) (CN 34496 30 [(2,6),(7,2),(11,1)] (CN 34350 31 [(2,1),(3,1),(5,2),(229,1)] CL CL) CL))) (CN 34801 30 [(13,1),(2677,1)] (CN 34700 30 [(2,2),(5,2),(347,1)] (CN 34531 31 [(7,1),(4933,1)] (CN 34530 30 [(2,1),(3,1),(5,1),(1151,1)] CL CL) CL) (CN 34727 31 [(7,1),(11,2),(41,1)] (CN 34726 30 [(2,1),(97,1),(179,1)] CL CL) CL)) (CN 35112 30 [(2,3),(3,1),(7,1),(11,1),(19,1)] (CN 35002 30 [(2,1),(11,1),(37,1),(43,1)] (CN 34802 31 [(2,1),(17401,1)] CL CL) CL) (CN 35239 30 [(131,1),(269,1)] (CN 35113 31 [(13,1),(37,1),(73,1)] CL CL) CL))))) (CN 38041 30 [(109,1),(349,1)] (CN 36758 33 [(2,1),(18379,1)] (CN 36534 31 [(2,1),(3,1),(6089,1)] (CN 36146 30 [(2,1),(11,1),(31,1),(53,1)] (CN 36116 30 [(2,2),(9029,1)] (CN 35759 30 [(35759,1)] CL CL) CL) (CN 36533 30 [(7,1),(17,1),(307,1)] (CN 36264 30 [(2,3),(3,1),(1511,1)] CL CL) CL)) (CN 36755 30 [(5,1),(7351,1)] (CN 36685 30 [(5,1),(11,1),(23,1),(29,1)] (CN 36678 30 [(2,1),(3,1),(6113,1)] CL CL) CL) (CN 36757 32 [(7,1),(59,1),(89,1)] (CN 36756 31 [(2,2),(3,2),(1021,1)] CL CL) CL))) (CN 37286 30 [(2,1),(103,1),(181,1)] (CN 36869 32 [(7,1),(23,1),(229,1)] (CN 36868 31 [(2,2),(13,1),(709,1)] (CN 36867 30 [(3,1),(12289,1)] CL CL) CL) (CN 37241 31 [(167,1),(223,1)] (CN 37240 30 [(2,3),(5,1),(7,2),(19,1)] CL CL) CL)) (CN 37454 30 [(2,1),(61,1),(307,1)] (CN 37288 32 [(2,3),(59,1),(79,1)] (CN 37287 31 [(3,3),(1381,1)] CL CL) CL) (CN 37814 30 [(2,1),(7,1),(37,1),(73,1)] (CN 37621 30 [(17,1),(2213,1)] CL CL) CL)))) (CN 38774 31 [(2,1),(19387,1)] (CN 38471 30 [(17,1),(31,1),(73,1)] (CN 38196 31 [(2,2),(3,2),(1061,1)] (CN 38195 30 [(5,1),(7639,1)] (CN 38042 31 [(2,1),(23,1),(827,1)] CL CL) CL) (CN 38198 33 [(2,1),(71,1),(269,1)] (CN 38197 32 [(38197,1)] CL CL) CL)) (CN 38668 30 [(2,2),(7,1),(1381,1)] (CN 38539 30 [(17,1),(2267,1)] (CN 38472 31 [(2,3),(3,1),(7,1),(229,1)] CL CL) CL) (CN 38773 30 [(7,1),(29,1),(191,1)] (CN 38669 31 [(38669,1)] CL CL) CL))) (CN 38835 31 [(3,2),(5,1),(863,1)] (CN 38808 31 [(2,3),(3,2),(7,2),(11,1)] (CN 38807 30 [(151,1),(257,1)] (CN 38775 32 [(3,1),(5,2),(11,1),(47,1)] CL CL) CL) (CN 38834 30 [(2,1),(19417,1)] (CN 38809 32 [(197,2)] CL CL) CL)) (CN 39502 31 [(2,1),(19751,1)] (CN 39205 30 [(5,1),(7841,1)] (CN 39014 30 [(2,1),(19507,1)] CL CL) CL) (CN 39858 31 [(2,1),(3,1),(7,1),(13,1),(73,1)] (CN 39644 31 [(2,2),(11,1),(17,1),(53,1)] CL CL) CL)))))))

def certT9 : CertTree :=
  (CN 53504 31 [(2,8),(11,1),(19,1)] (CN 47167 31 [(101,1),(467,1)] (CN 43503 33 [(3,1),(17,1),(853,1)] (CN 42135 31 [(3,1),(5,1),(53,2)] (CN 40964 31 [(2,2),(7,2),(11,1),(19,1)] (CN 40129 31 [(40129,1)] (CN 40075 32 [(5,2),(7,1),(229,1)] (CN 40074 31 [(2,1),(3,1),(6679,1)] CL CL) CL) (CN 40627 31 [(40627,1)] (CN 40335 31 [(3,1),(5,1),(2689,1)] CL CL) CL)) (CN 41271 31 [(3,1),(13757,1)] (CN 41252 31 [(2,2),(10313,1)] (CN 40965 32 [(3,1),(5,1),(2731,1)] CL CL) CL) (CN 41896 31 [(2,3),(5237,1)] (CN 41513 31 [(41513,1)] CL CL) CL))) (CN 42622 31 [(2,1),(101,1),(211,1)] (CN 42327 31 [(3,2),(4703,1)] (CN 42287 31 [(7,2),(863,1)] (CN 42136 32 [(2,3),(23,1),(229,1)] CL CL) CL) (CN 42500 32 [(2,2),(5,4),(17,1)] (CN 42499 31 [(42499,1)] CL CL) CL)) (CN 43375 32 [(5,3),(347,1)] (CN 43374 31 [(2,1),(3,1),(7229,1)] (CN 42623 32 [(7,1),(6089,1)] CL CL) CL) (CN 43502 32 [(2,1),(21751,1)] (CN 43501 31 [(41,1),(1061,1)] CL CL) CL)))) (CN 45799 31 [(13,2),(271,1)] (CN 44588 32 [(2,2),(71,1),(157,1)] (CN 44115 31 [(3,1),(5,1),(17,1),(173,1)] (CN 43891 31 [(43891,1)] (CN 43589 31 [(7,1),(13,1),(479,1)] CL CL) CL) (CN 44587 31 [(44587,1)] (CN 44116 32 [(2,2),(41,1),(269,1)] CL CL) CL)) (CN 45145 31 [(5,1),(9029,1)] (CN 44945 31 [(5,1),(89,1),(101,1)] (CN 44746 31 [(2,1),(13,1),(1721,1)] CL CL) CL) (CN 45729 31 [(3,2),(5081,1)] (CN 45238 31 [(2,1),(22619,1)] CL CL) CL))) (CN 46302 31 [(2,1),(3,1),(7717,1)] (CN 46086 32 [(2,1),(3,1),(7681,1)] (CN 46085 31 [(5,1),(13,1),(709,1)] (CN 45800 32 [(2,3),(5,2),(229,1)] CL CL) CL) (CN 46267 32 [(13,1),(3559,1)] (CN 46266 31 [(2,1),(3,1),(11,1),(701,1)] CL CL) CL)) (CN 46364 32 [(2,2),(67,1),(173,1)] (CN 46363 31 [(71,1),(653,1)] (CN 46303 32 [(19,1),(2437,1)] CL CL) CL) (CN 46498 32 [(2,1),(67,1),(347,1)] (CN 46497 31 [(3,1),(11,1),(1409,1)] CL CL) CL))))) (CN 51296 31 [(2,5),(7,1),(229,1)] (CN 48941 32 [(109,1),(449,1)] (CN 48089 31 [(19,1),(2531,1)] (CN 47669 31 [(73,1),(653,1)] (CN 47458 32 [(2,1),(61,1),(389,1)] (CN 47457 31 [(3,2),(5273,1)] CL CL) CL) (CN 47830 32 [(2,1),(5,1),(4783,1)] (CN 47829 31 [(3,1),(107,1),(149,1)] CL CL) CL)) (CN 48913 31 [(41,1),(1193,1)] (CN 48618 31 [(2,1),(3,2),(37,1),(73,1)] (CN 48090 32 [(2,1),(3,1),(5,1),(7,1),(229,1)] CL CL) CL) (CN 48940 31 [(2,2),(5,1),(2447,1)] (CN 48914 32 [(2,1),(37,1),(661,1)] CL CL) CL))) (CN 49717 33 [(83,1),(599,1)] (CN 49655 31 [(5,1),(9931,1)] (CN 49330 31 [(2,1),(5,1),(4933,1)] (CN 49158 31 [(2,1),(3,2),(2731,1)] CL CL) CL) (CN 49716 32 [(2,2),(3,2),(1381,1)] (CN 49715 31 [(5,1),(61,1),(163,1)] CL CL) CL)) (CN 50563 31 [(59,1),(857,1)] (CN 49809 31 [(3,1),(16603,1)] (CN 49718 34 [(2,1),(24859,1)] CL CL) CL) (CN 50971 31 [(50971,1)] (CN 50621 31 [(223,1),(227,1)] CL CL) CL)))) (CN 52050 31 [(2,1),(3,1),(5,2),(347,1)] (CN 51700 32 [(2,2),(5,2),(11,1),(47,1)] (CN 51594 31 [(2,1),(3,1),(8599,1)] (CN 51565 32 [(5,1),(10313,1)] (CN 51564 31 [(2,2),(3,1),(4297,1)] CL CL) CL) (CN 51699 31 [(3,1),(19,1),(907,1)] (CN 51595 32 [(5,1),(17,1),(607,1)] CL CL) CL)) (CN 51745 33 [(5,1),(79,1),(131,1)] (CN 51744 32 [(2,5),(3,1),(7,2),(11,1)] (CN 51743 31 [(59,1),(877,1)] CL CL) CL) (CN 52019 31 [(11,1),(4729,1)] (CN 51746 34 [(2,1),(25873,1)] CL CL) CL))) (CN 52922 32 [(2,1),(47,1),(563,1)] (CN 52669 32 [(31,1),(1699,1)] (CN 52668 31 [(2,2),(3,2),(7,1),(11,1),(19,1)] (CN 52576 31 [(2,5),(31,1),(53,1)] CL CL) CL) (CN 52921 31 [(11,1),(17,1),(283,1)] (CN 52670 33 [(2,1),(5,1),(23,1),(229,1)] CL CL) CL)) (CN 53433 32 [(3,3),(1979,1)] (CN 53432 31 [(2,3),(6679,1)] (CN 53144 31 [(2,3),(7,1),(13,1),(73,1)] CL CL) CL) (CN 53498 32 [(2,1),(23,1),(1163,1)] (CN 53497 31 [(61,1),(877,1)] CL CL) CL)))))) (CN 60112 32 [(2,4),(13,1),(17,2)] (CN 56432 32 [(2,4),(3527,1)] (CN 55303 32 [(29,1),(1907,1)] (CN 54620 32 [(2,2),(5,1),(2731,1)] (CN 54004 31 [(2,2),(23,1),(587,1)] (CN 53506 33 [(2,1),(31,1),(863,1)] (CN 53505 32 [(3,2),(5,1),(29,1),(41,1)] CL CL) CL) (CN 54619 31 [(193,1),(283,1)] (CN 54219 31 [(3,1),(11,1),(31,1),(53,1)] CL CL) CL)) (CN 55027 31 [(7,2),(1123,1)] (CN 54722 32 [(2,1),(27361,1)] (CN 54721 31 [(54721,1)] CL CL) CL) (CN 55302 31 [(2,1),(3,1),(13,1),(709,1)] (CN 55028 32 [(2,2),(13757,1)] CL CL) CL))) (CN 55861 32 [(13,1),(4297,1)] (CN 55563 32 [(3,1),(18521,1)] (CN 55562 31 [(2,1),(13,1),(2137,1)] (CN 55442 31 [(2,1),(19,1),(1459,1)] CL CL) CL) (CN 55860 31 [(2,2),(3,1),(5,1),(7,2),(19,1)] (CN 55564 33 [(2,2),(29,1),(479,1)] CL CL) CL)) (CN 56180 31 [(2,2),(5,1),(53,2)] (CN 55932 31 [(2,2),(3,1),(59,1),(79,1)] (CN 55862 33 [(2,1),(17,1),(31,1),(53,1)] CL CL) CL) (CN 56431 31 [(56431,1)] (CN 56181 32 [(3,1),(61,1),(307,1)] CL CL) CL)))) (CN 58213 31 [(23,1),(2531,1)] (CN 57833 31 [(151,1),(383,1)] (CN 56721 31 [(3,1),(7,1),(37,1),(73,1)] (CN 56667 31 [(3,1),(13,1),(1453,1)] (CN 56450 31 [(2,1),(5,2),(1129,1)] CL CL) CL) (CN 57551 31 [(13,1),(19,1),(233,1)] (CN 57458 31 [(2,1),(28729,1)] CL CL) CL)) (CN 58003 33 [(11,1),(5273,1)] (CN 58002 32 [(2,1),(3,1),(7,1),(1381,1)] (CN 58001 31 [(31,1),(1871,1)] CL CL) CL) (CN 58023 31 [(3,3),(7,1),(307,1)] (CN 58004 34 [(2,2),(17,1),(853,1)] CL CL) CL))) (CN 58522 33 [(2,1),(29,1),(1009,1)] (CN 58262 32 [(2,1),(29131,1)] (CN 58261 31 [(7,2),(29,1),(41,1)] (CN 58214 32 [(2,1),(13,1),(2239,1)] CL CL) CL) (CN 58521 32 [(3,1),(19507,1)] (CN 58520 31 [(2,3),(5,1),(7,1),(11,1),(19,1)] CL CL) CL)) (CN 60029 32 [(60029,1)] (CN 59787 32 [(3,2),(7,1),(13,1),(73,1)] (CN 58990 31 [(2,1),(5,1),(17,1),(347,1)] CL CL) CL) (CN 60031 34 [(173,1),(347,1)] (CN 60030 33 [(2,1),(3,2),(5,1),(23,1),(29,1)] CL CL) CL))))) (CN 66033 32 [(3,2),(11,1),(23,1),(29,1)] (CN 63204 32 [(2,2),(3,1),(23,1),(229,1)] (CN 61447 32 [(43,1),(1429,1)] (CN 60502 32 [(2,1),(13,2),(179,1)] (CN 60194 33 [(2,1),(30097,1)] (CN 60193 32 [(7,1),(8599,1)] CL CL) CL) (CN 61130 32 [(2,1),(5,1),(6113,1)] (CN 60503 33 [(17,1),(3559,1)] CL CL) CL)) (CN 62095 32 [(5,1),(11,1),(1129,1)] (CN 61878 32 [(2,1),(3,1),(10313,1)] (CN 61448 33 [(2,3),(7681,1)] CL CL) CL) (CN 62270 33 [(2,1),(5,1),(13,1),(479,1)] (CN 62269 32 [(73,1),(853,1)] CL CL) CL))) (CN 65061 32 [(3,2),(7229,1)] (CN 63934 32 [(2,1),(13,1),(2459,1)] (CN 63750 33 [(2,1),(3,1),(5,4),(17,1)] (CN 63749 32 [(7,2),(1301,1)] CL CL) CL) (CN 64120 33 [(2,3),(5,1),(7,1),(229,1)] (CN 64119 32 [(3,1),(11,1),(29,1),(67,1)] CL CL) CL)) (CN 65254 32 [(2,1),(7,1),(59,1),(79,1)] (CN 65063 34 [(65063,1)] (CN 65062 33 [(2,1),(32531,1)] CL CL) CL) (CN 65837 33 [(65837,1)] (CN 65836 32 [(2,2),(109,1),(151,1)] CL CL) CL)))) (CN 68700 33 [(2,2),(3,1),(5,2),(229,1)] (CN 66882 33 [(2,1),(3,1),(71,1),(157,1)] (CN 66269 32 [(7,1),(9467,1)] (CN 66207 32 [(3,1),(29,1),(761,1)] (CN 66034 33 [(2,1),(137,1),(241,1)] CL CL) CL) (CN 66881 32 [(47,1),(1423,1)] (CN 66769 32 [(23,1),(2903,1)] CL CL) CL)) (CN 67857 32 [(3,1),(22619,1)] (CN 67289 32 [(67289,1)] (CN 67034 32 [(2,1),(11,2),(277,1)] CL CL) CL) (CN 68699 32 [(68699,1)] (CN 68197 32 [(47,1),(1451,1)] CL CL) CL))) (CN 69453 32 [(3,2),(7717,1)] (CN 69129 32 [(3,2),(7681,1)] (CN 69062 32 [(2,1),(7,1),(4933,1)] (CN 68753 32 [(197,1),(349,1)] CL CL) CL) (CN 69359 32 [(43,1),(1613,1)] (CN 69197 32 [(69197,1)] CL CL) CL)) (CN 69603 32 [(3,1),(23201,1)] (CN 69455 34 [(5,1),(29,1),(479,1)] (CN 69454 33 [(2,1),(7,1),(11,2),(41,1)] CL CL) CL) (CN 69604 33 [(2,2),(17401,1)] CL CL)))))))

def certT10 : CertTree :=
  (CN 101126 33 [(2,1),(59,1),(857,1)] (CN 80259 34 [(3,1),(31,1),(863,1)] (CN 75323 32 [(75323,1)] (CN 73068 32 [(2,2),(3,1),(6089,1)] (CN 72232 32 [(2,3),(9029,1)] (CN 70478 32 [(2,1),(131,1),(269,1)] (CN 70226 32 [(2,1),(13,1),(37,1),(73,1)] (CN 70004 32 [(2,2),(11,1),(37,1),(43,1)] CL CL) CL) (CN 71417 32 [(17,1),(4201,1)] (CN 71187 32 [(3,1),(61,1),(389,1)] CL CL) CL)) (CN 72528 32 [(2,4),(3,1),(1511,1)] (CN 72307 32 [(72307,1)] (CN 72233 33 [(7,1),(17,1),(607,1)] CL CL) CL) (CN 72827 32 [(19,1),(3833,1)] (CN 72529 33 [(29,1),(41,1),(61,1)] CL CL) CL))) (CN 74574 32 [(2,1),(3,3),(1381,1)] (CN 73736 32 [(2,3),(13,1),(709,1)] (CN 73371 33 [(3,1),(37,1),(661,1)] (CN 73370 32 [(2,1),(5,1),(11,1),(23,1),(29,1)] CL CL) CL) (CN 73738 34 [(2,1),(7,1),(23,1),(229,1)] (CN 73737 33 [(3,3),(2731,1)] CL CL) CL)) (CN 74577 35 [(3,1),(24859,1)] (CN 74576 34 [(2,4),(59,1),(79,1)] (CN 74575 33 [(5,2),(19,1),(157,1)] CL CL) CL) (CN 75242 32 [(2,1),(17,1),(2213,1)] (CN 75179 32 [(13,1),(5783,1)] CL CL) CL)))) (CN 77617 33 [(77617,1)] (CN 77347 32 [(77347,1)] (CN 76395 33 [(3,1),(5,1),(11,1),(463,1)] (CN 76394 32 [(2,1),(38197,1)] (CN 76084 32 [(2,2),(23,1),(827,1)] CL CL) CL) (CN 77078 32 [(2,1),(17,1),(2267,1)] (CN 76396 34 [(2,2),(71,1),(269,1)] CL CL) CL)) (CN 77550 34 [(2,1),(3,1),(5,2),(11,1),(47,1)] (CN 77549 33 [(77549,1)] (CN 77548 32 [(2,2),(19387,1)] CL CL) CL) (CN 77616 32 [(2,4),(3,2),(7,2),(11,1)] (CN 77551 35 [(77551,1)] CL CL) CL))) (CN 79005 34 [(3,1),(5,1),(23,1),(229,1)] (CN 78028 32 [(2,2),(19507,1)] (CN 77619 35 [(3,1),(25873,1)] (CN 77618 34 [(2,1),(197,2)] CL CL) CL) (CN 79004 33 [(2,2),(19751,1)] (CN 78029 33 [(7,1),(71,1),(157,1)] CL CL) CL)) (CN 80149 33 [(80149,1)] (CN 80041 33 [(13,1),(47,1),(131,1)] (CN 79288 33 [(2,3),(11,1),(17,1),(53,1)] CL CL) CL) (CN 80258 33 [(2,1),(40129,1)] (CN 80150 34 [(2,1),(5,2),(7,1),(229,1)] CL CL) CL))))) (CN 90476 33 [(2,2),(22619,1)] (CN 85246 34 [(2,1),(7,1),(6089,1)] (CN 83793 34 [(3,1),(17,1),(31,1),(53,1)] (CN 81931 35 [(81931,1)] (CN 81930 34 [(2,1),(3,1),(5,1),(2731,1)] (CN 81929 33 [(81929,1)] CL CL) CL) (CN 83792 33 [(2,4),(5237,1)] (CN 82542 33 [(2,1),(3,1),(13757,1)] CL CL) CL)) (CN 84654 33 [(2,1),(3,2),(4703,1)] (CN 84272 34 [(2,4),(23,1),(229,1)] (CN 84271 33 [(11,1),(47,1),(163,1)] CL CL) CL) (CN 85245 33 [(3,1),(5,1),(5683,1)] (CN 84655 34 [(5,1),(16931,1)] CL CL) CL))) (CN 87393 33 [(3,1),(29131,1)] (CN 87004 33 [(2,2),(21751,1)] (CN 86750 33 [(2,1),(5,3),(347,1)] (CN 86327 33 [(173,1),(499,1)] CL CL) CL) (CN 87006 35 [(2,1),(3,1),(17,1),(853,1)] (CN 87005 34 [(5,1),(17401,1)] CL CL) CL)) (CN 89176 33 [(2,3),(71,1),(157,1)] (CN 87783 34 [(3,1),(29,1),(1009,1)] (CN 87782 33 [(2,1),(43891,1)] CL CL) CL) (CN 90291 34 [(3,1),(30097,1)] (CN 90290 33 [(2,1),(5,1),(9029,1)] CL CL) CL)))) (CN 95659 33 [(17,2),(331,1)] (CN 92534 34 [(2,1),(13,1),(3559,1)] (CN 92171 33 [(61,1),(1511,1)] (CN 91695 33 [(3,1),(5,1),(6113,1)] (CN 90615 33 [(3,1),(5,1),(7,1),(863,1)] CL CL) CL) (CN 92533 33 [(7,1),(13219,1)] (CN 92172 34 [(2,2),(3,1),(7681,1)] CL CL) CL)) (CN 93339 33 [(3,3),(3457,1)] (CN 92996 33 [(2,2),(67,1),(347,1)] (CN 92606 33 [(2,1),(19,1),(2437,1)] CL CL) CL) (CN 94916 33 [(2,2),(61,1),(389,1)] (CN 93635 33 [(5,1),(61,1),(307,1)] CL CL) CL))) (CN 97237 34 [(7,1),(29,1),(479,1)] (CN 96180 34 [(2,2),(3,1),(5,1),(7,1),(229,1)] (CN 96179 33 [(96179,1)] (CN 95660 34 [(2,2),(5,1),(4783,1)] CL CL) CL) (CN 97236 33 [(2,2),(3,2),(37,1),(73,1)] (CN 96705 33 [(3,2),(5,1),(7,1),(307,1)] CL CL) CL)) (CN 98316 33 [(2,2),(3,2),(2731,1)] (CN 97882 34 [(2,1),(109,1),(449,1)] (CN 97881 33 [(3,1),(7,1),(59,1),(79,1)] CL CL) CL) (CN 100323 33 [(3,2),(71,1),(157,1)] (CN 98317 34 [(98317,1)] CL CL) CL)))))) (CN 119575 35 [(5,2),(4783,1)] (CN 110056 33 [(2,3),(13757,1)] (CN 105339 34 [(3,1),(13,1),(37,1),(73,1)] (CN 103491 34 [(3,3),(3833,1)] (CN 103130 34 [(2,1),(5,1),(10313,1)] (CN 103129 33 [(13,1),(7933,1)] (CN 101942 33 [(2,1),(50971,1)] CL CL) CL) (CN 103490 33 [(2,1),(5,1),(79,1),(131,1)] (CN 103190 33 [(2,1),(5,1),(17,1),(607,1)] CL CL) CL)) (CN 104039 34 [(13,1),(53,1),(151,1)] (CN 104038 33 [(2,1),(11,1),(4729,1)] (CN 103492 35 [(2,2),(25873,1)] CL CL) CL) (CN 105338 33 [(2,1),(31,1),(1699,1)] (CN 105152 33 [(2,6),(31,1),(53,1)] CL CL) CL))) (CN 106996 33 [(2,2),(23,1),(1163,1)] (CN 105844 33 [(2,2),(47,1),(563,1)] (CN 105717 33 [(3,1),(131,1),(269,1)] (CN 105340 35 [(2,2),(5,1),(23,1),(229,1)] CL CL) CL) (CN 106866 33 [(2,1),(3,3),(1979,1)] (CN 106289 33 [(157,1),(677,1)] CL CL) CL)) (CN 109240 33 [(2,3),(5,1),(2731,1)] (CN 108438 33 [(2,1),(3,1),(11,1),(31,1),(53,1)] (CN 108041 33 [(108041,1)] CL CL) CL) (CN 109444 33 [(2,2),(27361,1)] (CN 109241 34 [(11,1),(9931,1)] CL CL) CL)))) (CN 113442 33 [(2,1),(3,1),(7,1),(37,1),(73,1)] (CN 111724 35 [(2,2),(17,1),(31,1),(53,1)] (CN 110607 35 [(3,1),(7,1),(23,1),(229,1)] (CN 110606 34 [(2,1),(29,1),(1907,1)] (CN 110605 33 [(5,1),(11,1),(2011,1)] CL CL) CL) (CN 111723 34 [(3,1),(167,1),(223,1)] (CN 111722 33 [(2,1),(13,1),(4297,1)] CL CL) CL)) (CN 112863 33 [(3,1),(17,1),(2213,1)] (CN 111865 34 [(5,1),(13,1),(1721,1)] (CN 111864 33 [(2,3),(3,1),(59,1),(79,1)] CL CL) CL) (CN 113153 33 [(113153,1)] (CN 112864 34 [(2,5),(3527,1)] CL CL) CL))) (CN 116427 33 [(3,1),(197,2)] (CN 116006 33 [(2,1),(11,1),(5273,1)] (CN 115103 33 [(31,1),(47,1),(79,1)] (CN 113443 34 [(11,1),(10313,1)] CL CL) CL) (CN 116008 35 [(2,3),(17,1),(853,1)] (CN 116007 34 [(3,1),(38669,1)] CL CL) CL)) (CN 117043 34 [(117043,1)] (CN 117042 33 [(2,1),(3,1),(19507,1)] (CN 116428 34 [(2,2),(13,1),(2239,1)] CL CL) CL) (CN 119574 34 [(2,1),(3,2),(7,1),(13,1),(73,1)] (CN 117044 35 [(2,2),(29,1),(1009,1)] CL CL) CL))))) (CN 130124 34 [(2,2),(32531,1)] (CN 123325 34 [(5,2),(4933,1)] (CN 120388 34 [(2,2),(30097,1)] (CN 120062 36 [(2,1),(173,1),(347,1)] (CN 120061 35 [(19,1),(71,1),(89,1)] (CN 120060 34 [(2,2),(3,2),(5,1),(23,1),(29,1)] CL CL) CL) (CN 120225 35 [(3,1),(5,2),(7,1),(229,1)] (CN 120224 34 [(2,5),(13,1),(17,2)] CL CL) CL)) (CN 121881 34 [(3,1),(40627,1)] (CN 121006 35 [(2,1),(17,1),(3559,1)] (CN 121005 34 [(3,2),(5,1),(2689,1)] CL CL) CL) (CN 122896 35 [(2,4),(7681,1)] (CN 122895 34 [(3,2),(5,1),(2731,1)] CL CL) CL))) (CN 126861 34 [(3,1),(7,2),(863,1)] (CN 124539 34 [(3,1),(41513,1)] (CN 123929 34 [(13,1),(9533,1)] (CN 123756 34 [(2,2),(3,1),(10313,1)] CL CL) CL) (CN 126408 34 [(2,3),(3,1),(23,1),(229,1)] (CN 124540 35 [(2,2),(5,1),(13,1),(479,1)] CL CL) CL)) (CN 127501 36 [(11,1),(67,1),(173,1)] (CN 127500 35 [(2,2),(3,1),(5,4),(17,1)] (CN 127499 34 [(59,1),(2161,1)] CL CL) CL) (CN 127869 35 [(3,1),(7,1),(6089,1)] (CN 127868 34 [(2,2),(13,1),(2459,1)] CL CL) CL)))) (CN 133765 36 [(5,1),(31,1),(863,1)] (CN 131674 35 [(2,1),(65837,1)] (CN 130508 34 [(2,2),(7,1),(59,1),(79,1)] (CN 130126 36 [(2,1),(65063,1)] (CN 130125 35 [(3,1),(5,3),(347,1)] CL CL) CL) (CN 131673 34 [(3,1),(43891,1)] (CN 130509 35 [(3,2),(17,1),(853,1)] CL CL) CL)) (CN 132068 35 [(2,2),(137,1),(241,1)] (CN 132067 34 [(13,1),(10159,1)] (CN 131675 36 [(5,2),(23,1),(229,1)] CL CL) CL) (CN 133764 35 [(2,2),(3,1),(71,1),(157,1)] (CN 133763 34 [(7,1),(97,1),(197,1)] CL CL) CL))) (CN 135714 34 [(2,1),(3,1),(22619,1)] (CN 134578 34 [(2,1),(67289,1)] (CN 134069 35 [(13,1),(10313,1)] (CN 134068 34 [(2,2),(11,2),(277,1)] CL CL) CL) (CN 134835 34 [(3,1),(5,1),(89,1),(101,1)] (CN 134579 35 [(59,1),(2281,1)] CL CL) CL)) (CN 138258 34 [(2,1),(3,2),(7681,1)] (CN 137400 35 [(2,3),(3,1),(5,2),(229,1)] (CN 137399 34 [(137399,1)] CL CL) CL) (CN 138801 34 [(3,1),(13,1),(3559,1)] CL CL)))))))

def certT11 : CertTree :=
  (CN 175566 35 [(2,1),(3,1),(29,1),(1009,1)] (CN 158009 35 [(158009,1)] (CN 149152 35 [(2,5),(59,1),(79,1)] (CN 144466 34 [(2,1),(7,1),(17,1),(607,1)] (CN 141125 34 [(5,3),(1129,1)] (CN 140008 34 [(2,3),(11,1),(37,1),(43,1)] (CN 138910 36 [(2,1),(5,1),(29,1),(479,1)] (CN 138909 35 [(3,1),(19,1),(2437,1)] CL CL) CL) (CN 140453 34 [(140453,1)] (CN 140009 35 [(140009,1)] CL CL) CL)) (CN 143007 34 [(3,1),(73,1),(653,1)] (CN 142489 34 [(89,1),(1601,1)] (CN 141577 34 [(31,1),(4567,1)] CL CL) CL) (CN 143879 34 [(143879,1)] (CN 143645 34 [(5,1),(28729,1)] CL CL) CL))) (CN 146742 35 [(2,1),(3,1),(37,1),(661,1)] (CN 145654 34 [(2,1),(19,1),(3833,1)] (CN 145058 35 [(2,1),(29,1),(41,1),(61,1)] (CN 145057 34 [(11,1),(13187,1)] CL CL) CL) (CN 146741 34 [(7,1),(20963,1)] (CN 145655 35 [(5,1),(29131,1)] CL CL) CL)) (CN 147476 36 [(2,2),(7,1),(23,1),(229,1)] (CN 147475 35 [(5,2),(17,1),(347,1)] (CN 147474 34 [(2,1),(3,3),(2731,1)] CL CL) CL) (CN 149151 34 [(3,1),(83,1),(599,1)] (CN 148965 34 [(3,1),(5,1),(9931,1)] CL CL) CL)))) (CN 155101 36 [(43,1),(3607,1)] (CN 152561 34 [(41,1),(61,2)] (CN 149975 34 [(5,2),(7,1),(857,1)] (CN 149154 37 [(2,1),(3,1),(24859,1)] (CN 149153 36 [(149153,1)] CL CL) CL) (CN 150485 35 [(5,1),(30097,1)] (CN 150484 34 [(2,2),(17,1),(2213,1)] CL CL) CL)) (CN 154695 35 [(3,1),(5,1),(10313,1)] (CN 154694 34 [(2,1),(77347,1)] (CN 154156 34 [(2,2),(17,1),(2267,1)] CL CL) CL) (CN 155100 35 [(2,2),(3,1),(5,2),(11,1),(47,1)] (CN 155099 34 [(7,1),(22157,1)] CL CL) CL))) (CN 156057 34 [(3,1),(11,1),(4729,1)] (CN 155236 35 [(2,2),(197,2)] (CN 155235 34 [(3,1),(5,1),(79,1),(131,1)] (CN 155102 37 [(2,1),(77551,1)] CL CL) CL) (CN 155238 37 [(2,1),(3,1),(25873,1)] (CN 155237 36 [(29,1),(53,1),(101,1)] CL CL) CL)) (CN 156611 34 [(7,1),(13,1),(1721,1)] (CN 156059 36 [(156059,1)] (CN 156058 35 [(2,1),(7,1),(71,1),(157,1)] CL CL) CL) (CN 158008 34 [(2,3),(19751,1)] (CN 157728 34 [(2,5),(3,1),(31,1),(53,1)] CL CL) CL))))) (CN 167585 35 [(5,1),(11,2),(277,1)] (CN 160882 34 [(2,1),(257,1),(313,1)] (CN 160298 34 [(2,1),(80149,1)] (CN 158576 35 [(2,4),(11,1),(17,1),(53,1)] (CN 158575 34 [(5,2),(6343,1)] (CN 158010 36 [(2,1),(3,1),(5,1),(23,1),(229,1)] CL CL) CL) (CN 159433 35 [(31,1),(37,1),(139,1)] (CN 159432 34 [(2,3),(3,1),(7,1),(13,1),(73,1)] CL CL) CL)) (CN 160516 34 [(2,2),(40129,1)] (CN 160300 36 [(2,2),(5,2),(7,1),(229,1)] (CN 160299 35 [(3,4),(1979,1)] CL CL) CL) (CN 160518 36 [(2,1),(3,1),(31,1),(863,1)] (CN 160517 35 [(7,1),(23,1),(997,1)] CL CL) CL))) (CN 163862 37 [(2,1),(81931,1)] (CN 163859 34 [(163859,1)] (CN 162657 34 [(3,2),(11,1),(31,1),(53,1)] (CN 160883 35 [(160883,1)] CL CL) CL) (CN 163861 36 [(163861,1)] (CN 163860 35 [(2,2),(3,1),(5,1),(2731,1)] CL CL) CL)) (CN 165085 36 [(5,1),(137,1),(241,1)] (CN 165084 35 [(2,2),(3,1),(13757,1)] (CN 165083 34 [(165083,1)] CL CL) CL) (CN 167584 34 [(2,5),(5237,1)] (CN 165239 34 [(373,1),(443,1)] CL CL) CL)))) (CN 173499 34 [(3,1),(151,1),(383,1)] (CN 170164 34 [(2,2),(19,1),(2239,1)] (CN 168543 35 [(3,2),(61,1),(307,1)] (CN 168542 34 [(2,1),(11,1),(47,1),(163,1)] (CN 167586 36 [(2,1),(3,1),(17,1),(31,1),(53,1)] CL CL) CL) (CN 170001 34 [(3,2),(13,1),(1453,1)] (CN 168544 36 [(2,5),(23,1),(229,1)] CL CL) CL)) (CN 172653 34 [(3,1),(13,1),(19,1),(233,1)] (CN 170492 35 [(2,2),(7,1),(6089,1)] (CN 170491 34 [(29,1),(5879,1)] CL CL) CL) (CN 172655 36 [(5,1),(7,1),(4933,1)] (CN 172654 35 [(2,1),(173,1),(499,1)] CL CL) CL))) (CN 174012 37 [(2,2),(3,1),(17,1),(853,1)] (CN 174009 34 [(3,1),(11,1),(5273,1)] (CN 173501 36 [(173501,1)] (CN 173500 35 [(2,2),(5,3),(347,1)] CL CL) CL) (CN 174011 36 [(37,1),(4703,1)] (CN 174010 35 [(2,1),(5,1),(17401,1)] CL CL) CL)) (CN 174785 34 [(5,1),(13,1),(2689,1)] (CN 174356 34 [(2,2),(7,1),(13,1),(479,1)] (CN 174013 38 [(7,1),(24859,1)] CL CL) CL) (CN 175565 34 [(5,1),(13,1),(37,1),(73,1)] (CN 174786 35 [(2,1),(3,1),(29131,1)] CL CL) CL)))))) (CN 221214 37 [(2,1),(3,1),(7,1),(23,1),(229,1)] (CN 203884 35 [(2,2),(50971,1)] (CN 192359 35 [(149,1),(1291,1)] (CN 181509 35 [(3,1),(17,1),(3559,1)] (CN 180582 36 [(2,1),(3,1),(30097,1)] (CN 180581 35 [(89,1),(2029,1)] (CN 176971 34 [(37,1),(4783,1)] CL CL) CL) (CN 180952 35 [(2,3),(22619,1)] (CN 180583 37 [(13,1),(29,1),(479,1)] CL CL) CL)) (CN 184345 37 [(5,1),(7,1),(23,1),(229,1)] (CN 184344 36 [(2,3),(3,1),(7681,1)] (CN 184343 35 [(83,1),(2221,1)] CL CL) CL) (CN 187271 36 [(7,1),(31,1),(863,1)] (CN 187270 35 [(2,1),(5,1),(61,1),(307,1)] CL CL) CL))) (CN 198621 35 [(3,2),(29,1),(761,1)] (CN 195763 35 [(163,1),(1201,1)] (CN 194474 35 [(2,1),(7,1),(29,1),(479,1)] (CN 192360 36 [(2,3),(3,1),(5,1),(7,1),(229,1)] CL CL) CL) (CN 196634 35 [(2,1),(98317,1)] (CN 195764 36 [(2,2),(109,1),(449,1)] CL CL) CL)) (CN 200647 36 [(283,1),(709,1)] (CN 200646 35 [(2,1),(3,2),(71,1),(157,1)] (CN 199967 35 [(199967,1)] CL CL) CL) (CN 202253 36 [(41,1),(4933,1)] (CN 202252 35 [(2,2),(59,1),(857,1)] CL CL) CL)))) (CN 210680 37 [(2,3),(5,1),(23,1),(229,1)] (CN 208077 35 [(3,1),(43,1),(1613,1)] (CN 206260 36 [(2,2),(5,1),(10313,1)] (CN 206259 35 [(3,1),(197,1),(349,1)] (CN 204591 35 [(3,1),(47,1),(1451,1)] CL CL) CL) (CN 206984 36 [(2,3),(25873,1)] (CN 206983 35 [(7,1),(29569,1)] CL CL) CL)) (CN 208815 35 [(3,1),(5,1),(13921,1)] (CN 208079 37 [(251,1),(829,1)] (CN 208078 36 [(2,1),(13,1),(53,1),(151,1)] CL CL) CL) (CN 210679 36 [(7,1),(30097,1)] (CN 210678 35 [(2,1),(3,1),(13,1),(37,1),(73,1)] CL CL) CL))) (CN 218482 36 [(2,1),(11,1),(9931,1)] (CN 211688 35 [(2,3),(47,1),(563,1)] (CN 211435 36 [(5,1),(7,2),(863,1)] (CN 211434 35 [(2,1),(3,1),(131,1),(269,1)] CL CL) CL) (CN 218481 35 [(3,1),(19,1),(3833,1)] (CN 217945 35 [(5,1),(7,1),(13,1),(479,1)] CL CL) CL)) (CN 220113 36 [(3,2),(37,1),(661,1)] (CN 220112 35 [(2,4),(13757,1)] (CN 218483 37 [(43,1),(5081,1)] CL CL) CL) (CN 221213 36 [(157,1),(1409,1)] (CN 221212 35 [(2,2),(29,1),(1907,1)] CL CL) CL))))) (CN 240450 37 [(2,1),(3,1),(5,2),(7,1),(229,1)] (CN 232855 35 [(5,1),(7,1),(6653,1)] (CN 225727 35 [(53,1),(4259,1)] (CN 223729 35 [(11,2),(43,2)] (CN 223448 36 [(2,3),(17,1),(31,1),(53,1)] (CN 223447 35 [(7,1),(137,1),(233,1)] CL CL) CL) (CN 223731 37 [(3,2),(24859,1)] (CN 223730 36 [(2,1),(5,1),(13,1),(1721,1)] CL CL) CL)) (CN 226886 36 [(2,1),(11,1),(10313,1)] (CN 226885 35 [(5,1),(45377,1)] (CN 225728 36 [(2,6),(3527,1)] CL CL) CL) (CN 231335 35 [(5,1),(13,1),(3559,1)] (CN 228793 35 [(228793,1)] CL CL) CL))) (CN 234089 38 [(234089,1)] (CN 234086 35 [(2,1),(117043,1)] (CN 232857 37 [(3,2),(25873,1)] (CN 232856 36 [(2,3),(13,1),(2239,1)] CL CL) CL) (CN 234088 37 [(2,3),(29,1),(1009,1)] (CN 234087 36 [(3,1),(7,1),(71,1),(157,1)] CL CL) CL)) (CN 240123 36 [(3,1),(13,1),(47,1),(131,1)] (CN 239150 37 [(2,1),(5,2),(4783,1)] (CN 239149 36 [(379,1),(631,1)] CL CL) CL) (CN 240449 36 [(11,1),(21859,1)] (CN 240124 37 [(2,2),(173,1),(347,1)] CL CL) CL)))) (CN 255737 36 [(23,1),(11119,1)] (CN 247858 36 [(2,1),(13,1),(9533,1)] (CN 245791 36 [(7,1),(13,1),(37,1),(73,1)] (CN 240777 37 [(3,2),(31,1),(863,1)] (CN 240776 36 [(2,3),(30097,1)] CL CL) CL) (CN 245793 38 [(3,1),(81931,1)] (CN 245792 37 [(2,5),(7681,1)] CL CL) CL)) (CN 252816 36 [(2,4),(3,1),(23,1),(229,1)] (CN 251379 36 [(3,2),(17,1),(31,1),(53,1)] (CN 247859 37 [(59,1),(4201,1)] CL CL) CL) (CN 255002 37 [(2,1),(11,1),(67,1),(173,1)] (CN 255001 36 [(23,1),(11087,1)] CL CL) CL))) (CN 261017 36 [(261017,1)] (CN 260250 36 [(2,1),(3,1),(5,3),(347,1)] (CN 255739 38 [(11,1),(67,1),(347,1)] (CN 255738 37 [(2,1),(3,1),(7,1),(6089,1)] CL CL) CL) (CN 260252 38 [(2,2),(65063,1)] (CN 260251 37 [(97,1),(2683,1)] CL CL) CL)) (CN 262179 36 [(3,2),(29131,1)] (CN 261019 38 [(11,1),(61,1),(389,1)] (CN 261018 37 [(2,1),(3,2),(17,1),(853,1)] CL CL) CL) (CN 263348 36 [(2,2),(65837,1)] CL CL)))))))

def certT12 : CertTree :=
  (CN 368690 39 [(2,1),(5,1),(7,1),(23,1),(229,1)] (CN 316019 36 [(11,1),(28729,1)] (CN 294950 36 [(2,1),(5,2),(17,1),(347,1)] (CN 277820 38 [(2,2),(5,1),(29,1),(479,1)] (CN 268138 36 [(2,1),(13,1),(10313,1)] (CN 267528 36 [(2,3),(3,1),(71,1),(157,1)] (CN 264136 36 [(2,3),(137,1),(241,1)] (CN 263350 38 [(2,1),(5,2),(23,1),(229,1)] CL CL) CL) (CN 267530 38 [(2,1),(5,1),(31,1),(863,1)] (CN 267529 37 [(17,1),(15737,1)] CL CL) CL)) (CN 276517 37 [(276517,1)] (CN 276516 36 [(2,2),(3,2),(7681,1)] (CN 271428 36 [(2,2),(3,1),(22619,1)] CL CL) CL) (CN 277819 37 [(367,1),(757,1)] (CN 277818 36 [(2,1),(3,1),(19,1),(2437,1)] CL CL) CL))) (CN 287290 36 [(2,1),(5,1),(28729,1)] (CN 282250 36 [(2,1),(5,3),(1129,1)] (CN 280018 37 [(2,1),(140009,1)] (CN 280017 36 [(3,4),(3457,1)] CL CL) CL) (CN 283154 36 [(2,1),(31,1),(4567,1)] (CN 282251 37 [(17,1),(16603,1)] CL CL) CL)) (CN 290115 36 [(3,3),(5,1),(7,1),(307,1)] (CN 287758 36 [(2,1),(143879,1)] (CN 287291 37 [(287291,1)] CL CL) CL) (CN 290117 38 [(37,1),(7841,1)] (CN 290116 37 [(2,2),(29,1),(41,1),(61,1)] CL CL) CL)))) (CN 309389 36 [(457,1),(677,1)] (CN 300970 37 [(2,1),(5,1),(30097,1)] (CN 299950 36 [(2,1),(5,2),(7,1),(857,1)] (CN 294952 38 [(2,3),(7,1),(23,1),(229,1)] (CN 294951 37 [(3,1),(98317,1)] CL CL) CL) (CN 300969 36 [(3,3),(71,1),(157,1)] (CN 299951 37 [(299951,1)] CL CL) CL)) (CN 305122 36 [(2,1),(41,1),(61,2)] (CN 302515 36 [(5,1),(17,1),(3559,1)] (CN 300971 38 [(11,1),(27361,1)] CL CL) CL) (CN 308312 36 [(2,3),(17,1),(2267,1)] (CN 305123 37 [(7,2),(13,1),(479,1)] CL CL) CL))) (CN 312117 36 [(3,1),(13,1),(53,1),(151,1)] (CN 310474 36 [(2,1),(29,1),(53,1),(101,1)] (CN 310204 36 [(2,2),(77551,1)] (CN 309390 37 [(2,1),(3,1),(5,1),(10313,1)] CL CL) CL) (CN 310476 38 [(2,2),(3,1),(25873,1)] (CN 310475 37 [(5,2),(11,1),(1129,1)] CL CL) CL)) (CN 313223 37 [(103,1),(3041,1)] (CN 313222 36 [(2,1),(7,1),(13,1),(1721,1)] (CN 312118 37 [(2,1),(156059,1)] CL CL) CL) (CN 315457 37 [(19,1),(16603,1)] (CN 315456 36 [(2,6),(3,1),(31,1),(53,1)] CL CL) CL))))) (CN 340328 36 [(2,3),(19,1),(2239,1)] (CN 327723 37 [(3,1),(11,1),(9931,1)] (CN 320598 36 [(2,1),(3,4),(1979,1)] (CN 317152 37 [(2,5),(11,1),(17,1),(53,1)] (CN 317151 36 [(3,2),(131,1),(269,1)] (CN 316020 37 [(2,2),(3,1),(5,1),(23,1),(229,1)] CL CL) CL) (CN 318867 36 [(3,1),(157,1),(677,1)] (CN 317153 38 [(239,1),(1327,1)] CL CL) CL)) (CN 325314 36 [(2,1),(3,2),(11,1),(31,1),(53,1)] (CN 320600 38 [(2,3),(5,2),(7,1),(229,1)] (CN 320599 37 [(523,1),(613,1)] CL CL) CL) (CN 327722 36 [(2,1),(163861,1)] (CN 325315 37 [(5,1),(65063,1)] CL CL) CL))) (CN 335171 37 [(335171,1)] (CN 330169 37 [(7,1),(101,1),(467,1)] (CN 330168 36 [(2,3),(3,1),(13757,1)] (CN 327724 38 [(2,2),(81931,1)] CL CL) CL) (CN 335170 36 [(2,1),(5,1),(11,2),(277,1)] (CN 330170 38 [(2,1),(5,1),(137,1),(241,1)] CL CL) CL)) (CN 335809 36 [(335809,1)] (CN 335173 39 [(335173,1)] (CN 335172 38 [(2,2),(3,1),(17,1),(31,1),(53,1)] CL CL) CL) (CN 337088 37 [(2,6),(23,1),(229,1)] (CN 337087 36 [(521,1),(647,1)] CL CL) CL)))) (CN 348025 39 [(5,2),(13921,1)] (CN 345647 36 [(345647,1)] (CN 340985 37 [(5,1),(47,1),(1451,1)] (CN 340984 36 [(2,3),(7,1),(6089,1)] (CN 340329 37 [(3,1),(11,1),(10313,1)] CL CL) CL) (CN 345310 37 [(2,1),(5,1),(7,1),(4933,1)] (CN 345309 36 [(3,1),(31,1),(47,1),(79,1)] CL CL) CL)) (CN 348022 36 [(2,1),(37,1),(4703,1)] (CN 347002 36 [(2,1),(173501,1)] (CN 345985 36 [(5,1),(69197,1)] CL CL) CL) (CN 348024 38 [(2,3),(3,1),(17,1),(853,1)] (CN 348023 37 [(13,1),(19,1),(1409,1)] CL CL) CL))) (CN 356797 37 [(7,1),(50971,1)] (CN 351132 37 [(2,2),(3,1),(29,1),(1009,1)] (CN 351131 36 [(11,1),(137,1),(233,1)] (CN 348026 40 [(2,1),(7,1),(24859,1)] CL CL) CL) (CN 353942 36 [(2,1),(37,1),(4783,1)] (CN 351133 38 [(351133,1)] CL CL) CL)) (CN 361166 39 [(2,1),(13,1),(29,1),(479,1)] (CN 361165 38 [(5,1),(7,1),(17,1),(607,1)] (CN 361164 37 [(2,2),(3,1),(30097,1)] CL CL) CL) (CN 368689 38 [(368689,1)] (CN 368688 37 [(2,4),(3,1),(7681,1)] CL CL) CL)))))) (CN 475728 37 [(2,4),(3,1),(11,1),(17,1),(53,1)] (CN 436965 38 [(3,1),(5,1),(29131,1)] (CN 402207 37 [(3,1),(13,1),(10313,1)] (CN 393268 37 [(2,2),(98317,1)] (CN 391527 37 [(3,3),(17,1),(853,1)] (CN 388948 37 [(2,2),(7,1),(29,1),(479,1)] (CN 374542 37 [(2,1),(7,1),(31,1),(863,1)] CL CL) CL) (CN 391529 39 [(23,1),(29,1),(587,1)] (CN 391528 38 [(2,3),(109,1),(449,1)] CL CL) CL)) (CN 401293 37 [(139,1),(2887,1)] (CN 395025 37 [(3,1),(5,2),(23,1),(229,1)] (CN 393269 38 [(29,1),(71,1),(191,1)] CL CL) CL) (CN 401295 39 [(3,1),(5,1),(31,1),(863,1)] (CN 401294 38 [(2,1),(283,1),(709,1)] CL CL) CL))) (CN 421360 38 [(2,4),(5,1),(23,1),(229,1)] (CN 407768 37 [(2,3),(50971,1)] (CN 404506 38 [(2,1),(41,1),(4933,1)] (CN 404505 37 [(3,2),(5,1),(89,1),(101,1)] CL CL) CL) (CN 421359 37 [(3,1),(140453,1)] (CN 413968 37 [(2,4),(25873,1)] CL CL) CL)) (CN 427467 37 [(3,1),(89,1),(1601,1)] (CN 423376 37 [(2,4),(47,1),(563,1)] (CN 422870 37 [(2,1),(5,1),(7,2),(863,1)] CL CL) CL) (CN 436964 37 [(2,2),(11,1),(9931,1)] (CN 431637 37 [(3,1),(143879,1)] CL CL) CL)))) (CN 447462 38 [(2,1),(3,2),(24859,1)] (CN 442428 38 [(2,2),(3,1),(7,1),(23,1),(229,1)] (CN 440226 38 [(2,1),(3,2),(37,1),(661,1)] (CN 440225 37 [(5,2),(17609,1)] (CN 436966 39 [(2,1),(43,1),(5081,1)] CL CL) CL) (CN 442427 37 [(43,1),(10289,1)] (CN 440227 39 [(440227,1)] CL CL) CL)) (CN 446896 38 [(2,4),(17,1),(31,1),(53,1)] (CN 446895 37 [(3,2),(5,1),(9931,1)] (CN 445211 37 [(13,1),(23,1),(1489,1)] CL CL) CL) (CN 447461 37 [(7,1),(97,1),(659,1)] (CN 446897 39 [(11,1),(40627,1)] CL CL) CL))) (CN 468175 37 [(5,2),(61,1),(307,1)] (CN 451457 39 [(43,1),(10499,1)] (CN 451456 38 [(2,7),(3527,1)] (CN 451455 37 [(3,1),(5,1),(30097,1)] CL CL) CL) (CN 465714 38 [(2,1),(3,2),(25873,1)] (CN 465713 37 [(31,1),(83,1),(181,1)] CL CL) CL)) (CN 468178 40 [(2,1),(234089,1)] (CN 468177 39 [(3,1),(156059,1)] (CN 468176 38 [(2,4),(29,1),(1009,1)] CL CL) CL) (CN 473185 37 [(5,1),(101,1),(937,1)] (CN 471923 37 [(471923,1)] CL CL) CL))))) (CN 505632 38 [(2,5),(3,1),(23,1),(229,1)] (CN 486185 38 [(5,1),(7,1),(29,1),(479,1)] (CN 480898 37 [(2,1),(11,1),(21859,1)] (CN 478299 38 [(3,1),(31,1),(37,1),(139,1)] (CN 478298 37 [(2,1),(379,1),(631,1)] (CN 475729 38 [(475729,1)] CL CL) CL) (CN 478301 40 [(61,1),(7841,1)] (CN 478300 39 [(2,2),(5,2),(4783,1)] CL CL) CL)) (CN 481554 37 [(2,1),(3,2),(31,1),(863,1)] (CN 480900 39 [(2,2),(3,1),(5,2),(7,1),(229,1)] (CN 480899 38 [(337,1),(1427,1)] CL CL) CL) (CN 486184 37 [(2,3),(60773,1)] (CN 485518 37 [(2,1),(11,1),(29,1),(761,1)] CL CL) CL))) (CN 495717 37 [(3,1),(373,1),(443,1)] (CN 491585 39 [(5,1),(98317,1)] (CN 491584 38 [(2,6),(7681,1)] (CN 491583 37 [(3,1),(163861,1)] CL CL) CL) (CN 491587 41 [(19,1),(25873,1)] (CN 491586 40 [(2,1),(3,1),(81931,1)] CL CL) CL)) (CN 502758 38 [(2,1),(3,2),(17,1),(31,1),(53,1)] (CN 502757 37 [(23,1),(21859,1)] (CN 495718 38 [(2,1),(59,1),(4201,1)] CL CL) CL) (CN 505631 37 [(7,2),(17,1),(607,1)] (CN 502759 39 [(19,1),(47,1),(563,1)] CL CL) CL)))) (CN 520504 40 [(2,3),(65063,1)] (CN 511478 40 [(2,1),(11,1),(67,1),(347,1)] (CN 511475 37 [(5,2),(41,1),(499,1)] (CN 510004 38 [(2,2),(11,1),(67,1),(173,1)] (CN 510003 37 [(3,3),(13,1),(1453,1)] CL CL) CL) (CN 511477 39 [(511477,1)] (CN 511476 38 [(2,2),(3,1),(7,1),(6089,1)] CL CL) CL)) (CN 520501 37 [(71,1),(7331,1)] (CN 517460 37 [(2,2),(5,1),(25873,1)] (CN 515951 37 [(515951,1)] CL CL) CL) (CN 520503 39 [(3,1),(173501,1)] (CN 520502 38 [(2,1),(97,1),(2683,1)] CL CL) CL))) (CN 524357 37 [(181,1),(2897,1)] (CN 522037 39 [(522037,1)] (CN 522036 38 [(2,2),(3,2),(17,1),(853,1)] (CN 522035 37 [(5,1),(131,1),(797,1)] CL CL) CL) (CN 522039 41 [(3,1),(7,1),(24859,1)] (CN 522038 40 [(2,1),(11,1),(61,1),(389,1)] CL CL) CL)) (CN 526697 37 [(193,1),(2729,1)] (CN 524359 39 [(11,1),(73,1),(653,1)] (CN 524358 38 [(2,1),(3,2),(29131,1)] CL CL) CL) (CN 526698 38 [(2,1),(3,2),(29,1),(1009,1)] CL CL)))))))

def certT13 : CertTree :=
  (CN 902915 42 [(5,1),(13,1),(29,1),(479,1)] (CN 670343 38 [(670343,1)] (CN 618779 38 [(7,1),(88397,1)] (CN 589904 40 [(2,4),(7,1),(23,1),(229,1)] (CN 553035 40 [(3,1),(5,1),(7,1),(23,1),(229,1)] (CN 542857 39 [(7,1),(77551,1)] (CN 542856 38 [(2,3),(3,1),(22619,1)] (CN 526700 40 [(2,2),(5,2),(23,1),(229,1)] CL CL) CL) (CN 553034 39 [(2,1),(276517,1)] (CN 553033 38 [(13,1),(19,1),(2239,1)] CL CL) CL)) (CN 580234 38 [(2,1),(37,1),(7841,1)] (CN 574582 38 [(2,1),(287291,1)] (CN 560036 38 [(2,2),(140009,1)] CL CL) CL) (CN 589903 39 [(589903,1)] (CN 589902 38 [(2,1),(3,1),(98317,1)] CL CL) CL))) (CN 601941 39 [(3,1),(283,1),(709,1)] (CN 599902 39 [(2,1),(299951,1)] (CN 599901 38 [(3,1),(199967,1)] (CN 595863 38 [(3,3),(29,1),(761,1)] CL CL) CL) (CN 601940 38 [(2,2),(5,1),(30097,1)] (CN 599903 40 [(263,1),(2281,1)] CL CL) CL)) (CN 605030 38 [(2,1),(5,1),(17,1),(3559,1)] (CN 601943 41 [(601943,1)] (CN 601942 40 [(2,1),(11,1),(27361,1)] CL CL) CL) (CN 616625 39 [(5,3),(4933,1)] (CN 616624 38 [(2,4),(17,1),(2267,1)] CL CL) CL)))) (CN 634305 39 [(3,1),(5,1),(7,2),(863,1)] (CN 626445 38 [(3,2),(5,1),(13921,1)] (CN 624235 38 [(5,1),(124847,1)] (CN 618781 40 [(107,1),(5783,1)] (CN 618780 39 [(2,2),(3,1),(5,1),(10313,1)] CL CL) CL) (CN 624237 40 [(3,1),(251,1),(829,1)] (CN 624236 39 [(2,2),(156059,1)] CL CL) CL)) (CN 632039 38 [(349,1),(1811,1)] (CN 626447 40 [(37,1),(16931,1)] (CN 626446 39 [(2,1),(103,1),(3041,1)] CL CL) CL) (CN 634304 38 [(2,6),(11,1),(17,1),(53,1)] (CN 632040 39 [(2,3),(3,1),(5,1),(23,1),(229,1)] CL CL) CL))) (CN 655448 39 [(2,3),(81931,1)] (CN 650629 38 [(7,1),(41,1),(2267,1)] (CN 641200 38 [(2,4),(5,2),(7,1),(229,1)] (CN 634306 40 [(2,1),(239,1),(1327,1)] CL CL) CL) (CN 655447 38 [(13,1),(127,1),(397,1)] (CN 650630 39 [(2,1),(5,1),(65063,1)] CL CL) CL)) (CN 660339 39 [(3,3),(37,1),(661,1)] (CN 660338 38 [(2,1),(7,1),(101,1),(467,1)] (CN 655449 40 [(3,1),(43,1),(5081,1)] CL CL) CL) (CN 660341 41 [(11,1),(173,1),(347,1)] (CN 660340 40 [(2,2),(5,1),(137,1),(241,1)] CL CL) CL))))) (CN 783057 40 [(3,1),(11,1),(61,1),(389,1)] (CN 702267 41 [(3,1),(234089,1)] (CN 680658 39 [(2,1),(3,1),(11,1),(10313,1)] (CN 670346 41 [(2,1),(335173,1)] (CN 670345 40 [(5,1),(13,1),(10313,1)] (CN 670344 39 [(2,3),(3,1),(17,1),(31,1),(53,1)] CL CL) CL) (CN 680657 38 [(680657,1)] (CN 674176 38 [(2,7),(23,1),(229,1)] CL CL) CL)) (CN 702264 38 [(2,3),(3,1),(29,1),(1009,1)] (CN 691294 38 [(2,1),(345647,1)] (CN 680659 40 [(7,2),(29,1),(479,1)] CL CL) CL) (CN 702266 40 [(2,1),(351133,1)] (CN 702265 39 [(5,1),(140453,1)] CL CL) CL))) (CN 722332 41 [(2,2),(13,1),(29,1),(479,1)] (CN 713594 39 [(2,1),(7,1),(50971,1)] (CN 707885 39 [(5,1),(31,1),(4567,1)] (CN 707884 38 [(2,2),(37,1),(4783,1)] CL CL) CL) (CN 722331 40 [(3,3),(31,1),(863,1)] (CN 722330 39 [(2,1),(5,1),(7,1),(17,1),(607,1)] CL CL) CL)) (CN 737380 41 [(2,2),(5,1),(7,1),(23,1),(229,1)] (CN 737379 40 [(3,2),(81931,1)] (CN 737378 39 [(2,1),(368689,1)] CL CL) CL) (CN 783056 39 [(2,4),(109,1),(449,1)] (CN 761167 39 [(11,1),(69197,1)] CL CL) CL)))) (CN 804415 40 [(5,1),(160883,1)] (CN 790050 39 [(2,1),(3,1),(5,2),(23,1),(229,1)] (CN 786537 39 [(3,3),(29131,1)] (CN 783059 42 [(41,1),(71,1),(269,1)] (CN 783058 41 [(2,1),(23,1),(29,1),(587,1)] CL CL) CL) (CN 786539 41 [(13,1),(17,1),(3559,1)] (CN 786538 40 [(2,1),(29,1),(71,1),(191,1)] CL CL) CL)) (CN 802590 41 [(2,1),(3,1),(5,1),(31,1),(863,1)] (CN 802589 40 [(802589,1)] (CN 802588 39 [(2,2),(283,1),(709,1)] CL CL) CL) (CN 804414 39 [(2,1),(3,1),(13,1),(10313,1)] (CN 802591 42 [(881,1),(911,1)] CL CL) CL))) (CN 873932 40 [(2,2),(43,1),(5081,1)] (CN 863274 39 [(2,1),(3,1),(143879,1)] (CN 846753 40 [(3,1),(17,1),(16603,1)] (CN 846752 39 [(2,5),(47,1),(563,1)] CL CL) CL) (CN 873931 39 [(23,1),(37997,1)] (CN 863275 40 [(5,2),(7,1),(4933,1)] CL CL) CL)) (CN 902912 39 [(2,8),(3527,1)] (CN 893794 39 [(2,1),(11,1),(40627,1)] (CN 880454 39 [(2,1),(440227,1)] CL CL) CL) (CN 902914 41 [(2,1),(43,1),(10499,1)] (CN 902913 40 [(3,1),(11,1),(27361,1)] CL CL) CL)))))) (CN 1044079 44 [(1044079,1)] (CN 983174 43 [(2,1),(19,1),(25873,1)] (CN 951459 41 [(3,1),(239,1),(1327,1)] (CN 943846 39 [(2,1),(471923,1)] (CN 936354 40 [(2,1),(3,1),(156059,1)] (CN 936353 39 [(11,1),(23,1),(3701,1)] (CN 907545 39 [(3,1),(5,1),(17,1),(3559,1)] CL CL) CL) (CN 936356 42 [(2,2),(234089,1)] (CN 936355 41 [(5,1),(7,1),(31,1),(863,1)] CL CL) CL)) (CN 946371 40 [(3,1),(19,1),(16603,1)] (CN 946370 39 [(2,1),(5,1),(101,1),(937,1)] (CN 943847 40 [(107,1),(8821,1)] CL CL) CL) (CN 951458 40 [(2,1),(475729,1)] (CN 951457 39 [(13,1),(73189,1)] CL CL) CL))) (CN 961801 42 [(827,1),(1163,1)] (CN 961798 39 [(2,1),(337,1),(1427,1)] (CN 956602 40 [(2,1),(61,1),(7841,1)] (CN 956601 39 [(3,2),(157,1),(677,1)] CL CL) CL) (CN 961800 41 [(2,3),(3,1),(5,2),(7,1),(229,1)] (CN 961799 40 [(19,1),(223,1),(227,1)] CL CL) CL)) (CN 983171 40 [(7,1),(140453,1)] (CN 983170 39 [(2,1),(5,1),(98317,1)] (CN 972370 39 [(2,1),(5,1),(7,1),(29,1),(479,1)] CL CL) CL) (CN 983173 42 [(983173,1)] (CN 983172 41 [(2,2),(3,1),(81931,1)] CL CL) CL)))) (CN 1025921 39 [(13,1),(53,1),(1489,1)] (CN 1011263 39 [(11,1),(149,1),(617,1)] (CN 1005517 40 [(29,1),(34673,1)] (CN 1005516 39 [(2,2),(3,2),(17,1),(31,1),(53,1)] (CN 991436 39 [(2,2),(59,1),(4201,1)] CL CL) CL) (CN 1005519 42 [(3,1),(335173,1)] (CN 1005518 41 [(2,1),(19,1),(47,1),(563,1)] CL CL) CL)) (CN 1022954 39 [(2,1),(511477,1)] (CN 1011265 41 [(5,1),(41,1),(4933,1)] (CN 1011264 40 [(2,6),(3,1),(23,1),(229,1)] CL CL) CL) (CN 1022956 41 [(2,2),(11,1),(67,1),(347,1)] (CN 1022955 40 [(3,1),(5,1),(47,1),(1451,1)] CL CL) CL))) (CN 1041008 41 [(2,4),(65063,1)] (CN 1034920 39 [(2,3),(5,1),(25873,1)] (CN 1031903 40 [(109,1),(9467,1)] (CN 1031902 39 [(2,1),(515951,1)] CL CL) CL) (CN 1041007 40 [(11,1),(101,1),(937,1)] (CN 1041006 39 [(2,1),(3,1),(173501,1)] CL CL) CL)) (CN 1044076 41 [(2,2),(11,1),(61,1),(389,1)] (CN 1044075 40 [(3,1),(5,2),(13921,1)] (CN 1044074 39 [(2,1),(522037,1)] CL CL) CL) (CN 1044078 43 [(2,1),(3,1),(7,1),(24859,1)] (CN 1044077 42 [(137,1),(7621,1)] CL CL) CL))))) (CN 1268610 40 [(2,1),(3,1),(5,1),(7,2),(863,1)] (CN 1179808 42 [(2,5),(7,1),(23,1),(229,1)] (CN 1106068 40 [(2,2),(276517,1)] (CN 1053399 41 [(3,1),(351133,1)] (CN 1053398 40 [(2,1),(19,2),(1459,1)] (CN 1053397 39 [(173,1),(6089,1)] CL CL) CL) (CN 1053401 43 [(1053401,1)] (CN 1053400 42 [(2,3),(5,2),(23,1),(229,1)] CL CL) CL)) (CN 1106071 43 [(17,1),(65063,1)] (CN 1106070 42 [(2,1),(3,1),(5,1),(7,1),(23,1),(229,1)] (CN 1106069 41 [(1106069,1)] CL CL) CL) (CN 1179807 41 [(3,1),(29,1),(71,1),(191,1)] (CN 1179806 40 [(2,1),(589903,1)] CL CL) CL))) (CN 1203886 43 [(2,1),(601943,1)] (CN 1203883 40 [(41,1),(29363,1)] (CN 1199806 40 [(2,1),(263,1),(2281,1)] (CN 1179809 43 [(193,1),(6113,1)] CL CL) CL) (CN 1203885 42 [(3,2),(5,1),(31,1),(863,1)] (CN 1203884 41 [(2,2),(11,1),(27361,1)] CL CL) CL)) (CN 1264079 40 [(79,1),(16001,1)] (CN 1237562 40 [(2,1),(107,1),(5783,1)] (CN 1203887 44 [(1203887,1)] CL CL) CL) (CN 1264081 42 [(7,1),(13,1),(29,1),(479,1)] (CN 1264080 41 [(2,4),(3,1),(5,1),(23,1),(229,1)] CL CL) CL)))) (CN 1320682 43 [(2,1),(11,1),(173,1),(347,1)] (CN 1310897 41 [(7,2),(31,1),(863,1)] (CN 1282401 40 [(3,2),(89,1),(1601,1)] (CN 1268612 42 [(2,2),(239,1),(1327,1)] (CN 1268611 41 [(19,1),(23,1),(2903,1)] CL CL) CL) (CN 1310896 40 [(2,4),(81931,1)] (CN 1301260 40 [(2,2),(5,1),(65063,1)] CL CL) CL)) (CN 1320679 40 [(17,1),(77687,1)] (CN 1310899 43 [(1310899,1)] (CN 1310898 42 [(2,1),(3,1),(43,1),(5081,1)] CL CL) CL) (CN 1320681 42 [(3,1),(440227,1)] (CN 1320680 41 [(2,3),(5,1),(137,1),(241,1)] CL CL) CL))) (CN 1382588 40 [(2,2),(345647,1)] (CN 1340691 42 [(3,1),(11,1),(40627,1)] (CN 1340690 41 [(2,1),(5,1),(13,1),(10313,1)] (CN 1340689 40 [(7,2),(27361,1)] CL CL) CL) (CN 1361318 40 [(2,1),(7,2),(29,1),(479,1)] (CN 1340692 43 [(2,2),(335173,1)] CL CL) CL)) (CN 1404533 41 [(13,1),(108041,1)] (CN 1404532 40 [(2,2),(351133,1)] (CN 1393475 40 [(5,2),(139,1),(401,1)] CL CL) CL) (CN 1404534 42 [(2,1),(3,1),(234089,1)] CL CL)))))))

def certT14 : CertTree :=
  (CN 2809066 42 [(2,1),(13,1),(108041,1)] (CN 1923602 43 [(2,1),(827,1),(1163,1)] (CN 1580099 40 [(17,1),(41,1),(2267,1)] (CN 1487154 40 [(2,1),(3,1),(59,1),(4201,1)] (CN 1456554 40 [(2,1),(3,1),(11,1),(29,1),(761,1)] (CN 1427187 40 [(3,1),(475729,1)] (CN 1415771 42 [(7,1),(41,1),(4933,1)] (CN 1415770 41 [(2,1),(5,1),(31,1),(4567,1)] CL CL) CL) (CN 1444664 40 [(2,3),(13,1),(29,1),(479,1)] (CN 1427188 41 [(2,2),(7,1),(50971,1)] CL CL) CL)) (CN 1474759 42 [(11,1),(13,1),(10313,1)] (CN 1474758 41 [(2,1),(3,2),(81931,1)] (CN 1474757 40 [(1474757,1)] CL CL) CL) (CN 1474761 44 [(3,1),(19,1),(25873,1)] (CN 1474760 43 [(2,3),(5,1),(7,1),(23,1),(229,1)] CL CL) CL))) (CN 1566118 44 [(2,1),(41,1),(71,1),(269,1)] (CN 1566115 41 [(5,1),(103,1),(3041,1)] (CN 1566114 40 [(2,1),(3,1),(11,1),(61,1),(389,1)] (CN 1552380 40 [(2,2),(3,1),(5,1),(25873,1)] CL CL) CL) (CN 1566117 43 [(3,2),(7,1),(24859,1)] (CN 1566116 42 [(2,2),(23,1),(29,1),(587,1)] CL CL) CL)) (CN 1573077 42 [(3,1),(11,1),(73,1),(653,1)] (CN 1573076 41 [(2,2),(29,1),(71,1),(191,1)] (CN 1573075 40 [(5,2),(7,1),(89,1),(101,1)] CL CL) CL) (CN 1573079 44 [(1573079,1)] (CN 1573078 43 [(2,1),(13,1),(17,1),(3559,1)] CL CL) CL)))) (CN 1843451 41 [(37,1),(49823,1)] (CN 1805827 41 [(1805827,1)] (CN 1685441 41 [(1685441,1)] (CN 1580101 42 [(31,1),(50971,1)] (CN 1580100 41 [(2,2),(3,1),(5,2),(23,1),(229,1)] CL CL) CL) (CN 1787589 41 [(3,4),(29,1),(761,1)] (CN 1769713 41 [(11,1),(160883,1)] CL CL) CL)) (CN 1805830 44 [(2,1),(5,1),(13,1),(29,1),(479,1)] (CN 1805829 43 [(3,1),(601943,1)] (CN 1805828 42 [(2,2),(43,1),(10499,1)] CL CL) CL) (CN 1815091 42 [(23,1),(53,1),(1489,1)] (CN 1815090 41 [(2,1),(3,1),(5,1),(17,1),(3559,1)] CL CL) CL))) (CN 1902916 41 [(2,2),(475729,1)] (CN 1872711 43 [(3,2),(251,1),(829,1)] (CN 1872710 42 [(2,1),(5,1),(7,1),(31,1),(863,1)] (CN 1872709 41 [(337,1),(5557,1)] CL CL) CL) (CN 1872713 45 [(1872713,1)] (CN 1872712 44 [(2,3),(234089,1)] CL CL) CL)) (CN 1913204 41 [(2,2),(61,1),(7841,1)] (CN 1902918 43 [(2,1),(3,1),(239,1),(1327,1)] (CN 1902917 42 [(1902917,1)] CL CL) CL) (CN 1923601 42 [(17,1),(113153,1)] (CN 1923600 41 [(2,4),(3,1),(5,2),(7,1),(229,1)] CL CL) CL))))) (CN 2359618 44 [(2,1),(193,1),(6113,1)] (CN 2022530 43 [(2,1),(5,1),(41,1),(4933,1)] (CN 2011035 41 [(3,1),(5,1),(13,1),(10313,1)] (CN 1966346 42 [(2,1),(983173,1)] (CN 1966345 41 [(5,1),(29,1),(71,1),(191,1)] (CN 1944740 41 [(2,2),(5,1),(7,1),(29,1),(479,1)] CL CL) CL) (CN 1966348 44 [(2,2),(19,1),(25873,1)] (CN 1966347 43 [(3,2),(43,1),(5081,1)] CL CL) CL)) (CN 2011038 44 [(2,1),(3,1),(335173,1)] (CN 2011037 43 [(7,1),(287291,1)] (CN 2011036 42 [(2,2),(19,1),(47,1),(563,1)] CL CL) CL) (CN 2022529 42 [(67,1),(30187,1)] (CN 2022528 41 [(2,7),(3,1),(23,1),(229,1)] CL CL) CL))) (CN 2212139 42 [(67,1),(137,1),(241,1)] (CN 2106800 43 [(2,4),(5,2),(23,1),(229,1)] (CN 2106799 42 [(787,1),(2677,1)] (CN 2106798 41 [(2,1),(3,1),(351133,1)] CL CL) CL) (CN 2106802 45 [(2,1),(1053401,1)] (CN 2106801 44 [(3,2),(234089,1)] CL CL) CL)) (CN 2212142 45 [(2,1),(17,1),(65063,1)] (CN 2212141 44 [(2212141,1)] (CN 2212140 43 [(2,2),(3,1),(5,1),(7,1),(23,1),(229,1)] CL CL) CL) (CN 2359617 43 [(3,1),(13,1),(17,1),(3559,1)] (CN 2359616 42 [(2,6),(7,1),(23,1),(229,1)] CL CL) CL)))) (CN 2621797 44 [(2621797,1)] (CN 2407774 46 [(2,1),(1203887,1)] (CN 2407771 43 [(2407771,1)] (CN 2407770 42 [(2,1),(3,2),(5,1),(31,1),(863,1)] (CN 2391505 42 [(5,1),(61,1),(7841,1)] CL CL) CL) (CN 2407773 45 [(3,1),(881,1),(911,1)] (CN 2407772 44 [(2,2),(601943,1)] CL CL) CL)) (CN 2528162 43 [(2,1),(7,1),(13,1),(29,1),(479,1)] (CN 2528161 42 [(2528161,1)] (CN 2457935 42 [(5,1),(19,1),(25873,1)] CL CL) CL) (CN 2621796 43 [(2,2),(3,1),(43,1),(5081,1)] (CN 2621795 42 [(5,1),(11,1),(73,1),(653,1)] CL CL) CL))) (CN 2681383 43 [(383,1),(7001,1)] (CN 2641363 43 [(2641363,1)] (CN 2641362 42 [(2,1),(3,1),(440227,1)] (CN 2621798 45 [(2,1),(1310899,1)] CL CL) CL) (CN 2681382 42 [(2,1),(3,1),(11,1),(40627,1)] (CN 2641364 44 [(2,2),(11,1),(173,1),(347,1)] CL CL) CL)) (CN 2765177 43 [(2765177,1)] (CN 2765176 42 [(2,3),(345647,1)] (CN 2681384 44 [(2,3),(335173,1)] CL CL) CL) (CN 2786951 43 [(37,1),(75323,1)] (CN 2786950 42 [(2,1),(5,2),(139,1),(401,1)] CL CL) CL)))))) (CN 3889480 43 [(2,3),(5,1),(7,1),(29,1),(479,1)] (CN 3132236 46 [(2,2),(41,1),(71,1),(269,1)] (CN 2949520 44 [(2,4),(5,1),(7,1),(23,1),(229,1)] (CN 2831542 44 [(2,1),(7,1),(41,1),(4933,1)] (CN 2809069 45 [(2809069,1)] (CN 2809068 44 [(2,2),(3,1),(234089,1)] (CN 2809067 43 [(113,1),(24859,1)] CL CL) CL) (CN 2831541 43 [(3,1),(107,1),(8821,1)] (CN 2831540 42 [(2,2),(5,1),(31,1),(4567,1)] CL CL) CL)) (CN 2854377 44 [(3,2),(239,1),(1327,1)] (CN 2854376 43 [(2,3),(7,1),(50971,1)] (CN 2854375 42 [(5,4),(4567,1)] CL CL) CL) (CN 2949519 43 [(3,1),(983173,1)] (CN 2949518 42 [(2,1),(11,1),(13,1),(10313,1)] CL CL) CL))) (CN 3104760 42 [(2,3),(3,1),(5,1),(25873,1)] (CN 2949523 47 [(2949523,1)] (CN 2949522 46 [(2,1),(3,1),(19,1),(25873,1)] (CN 2949521 45 [(2949521,1)] CL CL) CL) (CN 2974309 43 [(13,1),(228793,1)] (CN 2974308 42 [(2,2),(3,1),(59,1),(4201,1)] CL CL) CL)) (CN 3132233 43 [(13,1),(17,1),(14173,1)] (CN 3132232 42 [(2,3),(23,1),(29,1),(587,1)] (CN 3104761 43 [(11,1),(17,1),(16603,1)] CL CL) CL) (CN 3132235 45 [(5,1),(37,1),(16931,1)] (CN 3132234 44 [(2,1),(3,2),(7,1),(24859,1)] CL CL) CL)))) (CN 3611657 43 [(7,1),(515951,1)] (CN 3277247 43 [(23,1),(89,1),(1601,1)] (CN 3160201 43 [(11,1),(287291,1)] (CN 3160200 42 [(2,3),(3,1),(5,2),(23,1),(229,1)] (CN 3132237 47 [(3,1),(1044079,1)] CL CL) CL) (CN 3160203 45 [(3,1),(1053401,1)] (CN 3160202 44 [(2,1),(31,1),(50971,1)] CL CL) CL)) (CN 3470027 43 [(11,1),(19,1),(16603,1)] (CN 3370883 44 [(3370883,1)] (CN 3370882 43 [(2,1),(1685441,1)] CL CL) CL) (CN 3539427 44 [(3,1),(193,1),(6113,1)] (CN 3539426 43 [(2,1),(11,1),(160883,1)] CL CL) CL))) (CN 3686903 44 [(11,1),(335173,1)] (CN 3611660 46 [(2,2),(5,1),(13,1),(29,1),(479,1)] (CN 3611659 45 [(101,1),(35759,1)] (CN 3611658 44 [(2,1),(3,1),(601943,1)] CL CL) CL) (CN 3686902 43 [(2,1),(37,1),(49823,1)] (CN 3611661 47 [(3,1),(1203887,1)] CL CL) CL)) (CN 3805836 45 [(2,2),(3,1),(239,1),(1327,1)] (CN 3805835 44 [(5,1),(11,1),(69197,1)] (CN 3805834 43 [(2,1),(1902917,1)] CL CL) CL) (CN 3847204 44 [(2,2),(827,1),(1163,1)] (CN 3847203 43 [(3,3),(89,1),(1601,1)] CL CL) CL))))) (CN 4719234 44 [(2,1),(3,1),(13,1),(17,1),(3559,1)] (CN 4213601 44 [(7,1),(601943,1)] (CN 4022073 43 [(3,2),(11,1),(40627,1)] (CN 3932695 44 [(5,1),(13,1),(17,1),(3559,1)] (CN 3932694 43 [(2,1),(3,2),(43,1),(5081,1)] (CN 3889481 44 [(17,1),(228793,1)] CL CL) CL) (CN 3932697 46 [(3,1),(1310899,1)] (CN 3932696 45 [(2,3),(19,1),(25873,1)] CL CL) CL)) (CN 4022076 46 [(2,2),(3,1),(335173,1)] (CN 4022075 45 [(5,2),(160883,1)] (CN 4022074 44 [(2,1),(7,1),(287291,1)] CL CL) CL) (CN 4213600 43 [(2,5),(5,2),(23,1),(229,1)] (CN 4022077 47 [(67,1),(173,1),(347,1)] CL CL) CL))) (CN 4424280 43 [(2,3),(3,1),(5,1),(7,1),(23,1),(229,1)] (CN 4213604 47 [(2,2),(1053401,1)] (CN 4213603 46 [(17,1),(59,1),(4201,1)] (CN 4213602 45 [(2,1),(3,2),(234089,1)] CL CL) CL) (CN 4369663 44 [(17,1),(37,1),(6947,1)] (CN 4369662 43 [(2,1),(3,2),(11,1),(29,1),(761,1)] CL CL) CL)) (CN 4424283 46 [(3,2),(19,1),(25873,1)] (CN 4424282 45 [(2,1),(2212141,1)] (CN 4424281 44 [(53,1),(83477,1)] CL CL) CL) (CN 4719233 43 [(59,1),(79987,1)] (CN 4424284 47 [(2,2),(17,1),(65063,1)] CL CL) CL)))) (CN 5362769 46 [(17,1),(19,1),(16603,1)] (CN 4915871 45 [(47,1),(104593,1)] (CN 4719237 47 [(3,1),(1573079,1)] (CN 4719236 46 [(2,2),(193,1),(6113,1)] (CN 4719235 45 [(5,1),(107,1),(8821,1)] CL CL) CL) (CN 4915870 44 [(2,1),(5,1),(19,1),(25873,1)] (CN 4783010 44 [(2,1),(5,1),(61,1),(7841,1)] CL CL) CL)) (CN 5056325 46 [(5,2),(41,1),(4933,1)] (CN 5056324 45 [(2,2),(7,1),(13,1),(29,1),(479,1)] (CN 5056323 44 [(3,1),(1685441,1)] CL CL) CL) (CN 5362768 45 [(2,4),(335173,1)] (CN 5362767 44 [(3,5),(29,1),(761,1)] CL CL) CL))) (CN 5618137 46 [(7,1),(881,1),(911,1)] (CN 5530355 46 [(5,1),(17,1),(65063,1)] (CN 5530354 45 [(2,1),(2765177,1)] (CN 5530353 44 [(3,1),(37,1),(49823,1)] CL CL) CL) (CN 5618136 45 [(2,3),(3,1),(234089,1)] (CN 5618135 44 [(5,1),(103,1),(10909,1)] CL CL) CL)) (CN 5708752 44 [(2,4),(7,1),(50971,1)] (CN 5618139 48 [(3,1),(1872713,1)] (CN 5618138 47 [(2,1),(2809069,1)] CL CL) CL) (CN 5708753 45 [(17,1),(335809,1)] CL CL)))))))

def certT15 : CertTree :=
  (CN 17697138 52 [(2,1),(3,1),(2949523,1)] (CN 9831742 47 [(2,1),(47,1),(104593,1)] (CN 7865392 46 [(2,4),(19,1),(25873,1)] (CN 6554494 45 [(2,1),(23,1),(89,1),(1601,1)] (CN 5899046 49 [(2,1),(2949523,1)] (CN 5899043 46 [(5899043,1)] (CN 5899042 45 [(2,1),(2949521,1)] (CN 5899041 44 [(3,3),(43,1),(5081,1)] CL CL) CL) (CN 5899045 48 [(5,1),(193,1),(6113,1)] (CN 5899044 47 [(2,2),(3,1),(19,1),(25873,1)] CL CL) CL)) (CN 6320405 46 [(5,1),(7,1),(13,1),(29,1),(479,1)] (CN 6320404 45 [(2,2),(31,1),(50971,1)] (CN 6320403 44 [(3,3),(234089,1)] CL CL) CL) (CN 6435323 45 [(89,1),(72307,1)] (CN 6320406 47 [(2,1),(3,1),(1053401,1)] CL CL) CL))) (CN 7223321 46 [(7,1),(109,1),(9467,1)] (CN 7078854 46 [(2,1),(3,1),(193,1),(6113,1)] (CN 7078853 45 [(127,1),(139,1),(401,1)] (CN 6554495 46 [(5,1),(1310899,1)] CL CL) CL) (CN 7223320 45 [(2,3),(5,1),(13,1),(29,1),(479,1)] (CN 7078855 47 [(5,1),(7,1),(41,1),(4933,1)] CL CL) CL)) (CN 7373806 46 [(2,1),(11,1),(335173,1)] (CN 7373805 45 [(3,1),(5,1),(19,1),(25873,1)] (CN 7223322 47 [(2,1),(3,1),(1203887,1)] CL CL) CL) (CN 7865391 45 [(3,1),(2621797,1)] (CN 7373807 47 [(7,1),(1053401,1)] CL CL) CL)))) (CN 8427207 48 [(3,1),(2809069,1)] (CN 8044152 47 [(2,3),(3,1),(335173,1)] (CN 7865395 49 [(5,1),(1573079,1)] (CN 7865394 48 [(2,1),(3,1),(1310899,1)] (CN 7865393 47 [(7865393,1)] CL CL) CL) (CN 8044151 46 [(647,1),(12433,1)] (CN 8044150 45 [(2,1),(5,2),(160883,1)] CL CL) CL)) (CN 8427204 45 [(2,2),(3,2),(234089,1)] (CN 8044154 49 [(2,1),(67,1),(173,1),(347,1)] (CN 8044153 48 [(13,1),(107,1),(5783,1)] CL CL) CL) (CN 8427206 47 [(2,1),(17,1),(59,1),(4201,1)] (CN 8427205 46 [(5,1),(1685441,1)] CL CL) CL))) (CN 8848567 48 [(7,2),(13,1),(29,1),(479,1)] (CN 8848564 45 [(2,2),(2212141,1)] (CN 8427209 50 [(7,1),(1203887,1)] (CN 8427208 49 [(2,3),(1053401,1)] CL CL) CL) (CN 8848566 47 [(2,1),(3,2),(19,1),(25873,1)] (CN 8848565 46 [(5,1),(11,1),(160883,1)] CL CL) CL)) (CN 9566020 46 [(2,2),(5,1),(61,1),(7841,1)] (CN 8848569 50 [(3,1),(2949523,1)] (CN 8848568 49 [(2,3),(17,1),(65063,1)] CL CL) CL) (CN 9831741 46 [(3,1),(23,1),(89,1),(1601,1)] (CN 9566021 47 [(127,1),(75323,1)] CL CL) CL))))) (CN 14157707 46 [(43,1),(337,1),(977,1)] (CN 11798090 48 [(2,1),(5,1),(193,1),(6113,1)] (CN 11417506 46 [(2,1),(17,1),(335809,1)] (CN 11060709 47 [(3,1),(11,1),(335173,1)] (CN 11060708 46 [(2,2),(2765177,1)] (CN 9831743 48 [(31,1),(239,1),(1327,1)] CL CL) CL) (CN 11060711 49 [(79,1),(140009,1)] (CN 11060710 48 [(2,1),(5,1),(17,1),(65063,1)] CL CL) CL)) (CN 11417509 49 [(11417509,1)] (CN 11417508 48 [(2,2),(3,2),(239,1),(1327,1)] (CN 11417507 47 [(11417507,1)] CL CL) CL) (CN 11798089 47 [(1259,1),(9371,1)] (CN 11798088 46 [(2,3),(3,1),(19,1),(25873,1)] CL CL) CL))) (CN 12640812 49 [(2,2),(3,1),(1053401,1)] (CN 12640809 46 [(3,1),(17,1),(59,1),(4201,1)] (CN 11798092 50 [(2,2),(2949523,1)] (CN 11798091 49 [(3,2),(1310899,1)] CL CL) CL) (CN 12640811 48 [(419,1),(30169,1)] (CN 12640810 47 [(2,1),(5,1),(7,1),(13,1),(29,1),(479,1)] CL CL) CL)) (CN 13108989 47 [(3,1),(17,1),(37,1),(6947,1)] (CN 13108988 46 [(2,2),(23,1),(89,1),(1601,1)] (CN 12640813 50 [(163,1),(77551,1)] CL CL) CL) (CN 13108991 49 [(7,1),(1872713,1)] (CN 13108990 48 [(2,1),(5,1),(1310899,1)] CL CL) CL)))) (CN 16088308 50 [(2,2),(67,1),(173,1),(347,1)] (CN 14747613 48 [(3,1),(47,1),(104593,1)] (CN 14157710 49 [(2,1),(5,1),(7,1),(41,1),(4933,1)] (CN 14157709 48 [(14157709,1)] (CN 14157708 47 [(2,2),(3,1),(193,1),(6113,1)] CL CL) CL) (CN 14747612 47 [(2,2),(11,1),(335173,1)] (CN 14157711 50 [(3,2),(1573079,1)] CL CL) CL)) (CN 16088305 47 [(5,1),(83,1),(38767,1)] (CN 14747615 50 [(5,1),(2949523,1)] (CN 14747614 49 [(2,1),(7,1),(1053401,1)] CL CL) CL) (CN 16088307 49 [(3,1),(17,1),(19,1),(16603,1)] (CN 16088306 48 [(2,1),(13,1),(107,1),(5783,1)] CL CL) CL))) (CN 16854418 52 [(2,1),(7,1),(1203887,1)] (CN 16854415 49 [(5,1),(3370883,1)] (CN 16854414 48 [(2,1),(3,1),(2809069,1)] (CN 16854413 47 [(79,1),(191,1),(1117,1)] CL CL) CL) (CN 16854417 51 [(3,2),(1872713,1)] (CN 16854416 50 [(2,4),(1053401,1)] CL CL) CL)) (CN 17697135 49 [(3,1),(5,1),(193,1),(6113,1)] (CN 17697134 48 [(2,1),(7,2),(13,1),(29,1),(479,1)] (CN 17697133 47 [(17697133,1)] CL CL) CL) (CN 17697137 51 [(37,1),(61,1),(7841,1)] (CN 17697136 50 [(2,4),(17,1),(65063,1)] CL CL) CL)))))) (CN 50563252 51 [(2,2),(163,1),(77551,1)] (CN 29495229 51 [(3,1),(31,1),(239,1),(1327,1)] (CN 23596182 49 [(2,1),(3,2),(1310899,1)] (CN 22121419 48 [(1531,1),(14449,1)] (CN 19663485 49 [(3,1),(5,1),(1310899,1)] (CN 19663484 48 [(2,2),(47,1),(104593,1)] (CN 17697139 53 [(17697139,1)] CL CL) CL) (CN 19663487 51 [(19663487,1)] (CN 19663486 50 [(2,1),(31,1),(239,1),(1327,1)] CL CL) CL)) (CN 22121422 51 [(2,1),(79,1),(140009,1)] (CN 22121421 50 [(3,1),(7,1),(1053401,1)] (CN 22121420 49 [(2,2),(5,1),(17,1),(65063,1)] CL CL) CL) (CN 23596181 48 [(7,1),(3370883,1)] (CN 22121423 52 [(23,1),(827,1),(1163,1)] CL CL) CL))) (CN 25281624 50 [(2,3),(3,1),(1053401,1)] (CN 23596185 52 [(3,1),(5,1),(1573079,1)] (CN 23596184 51 [(2,3),(2949523,1)] (CN 23596183 50 [(13,1),(23,1),(53,1),(1489,1)] CL CL) CL) (CN 25281623 49 [(23,1),(241,1),(4561,1)] (CN 25281622 48 [(2,1),(419,1),(30169,1)] CL CL) CL)) (CN 25281627 53 [(3,1),(7,1),(1203887,1)] (CN 25281626 52 [(2,1),(163,1),(77551,1)] (CN 25281625 51 [(5,3),(41,1),(4933,1)] CL CL) CL) (CN 29495228 50 [(2,2),(7,1),(1053401,1)] (CN 29495227 49 [(593,1),(49739,1)] CL CL) CL)))) (CN 39326971 50 [(71,1),(553901,1)] (CN 35394274 51 [(2,1),(37,1),(61,1),(7841,1)] (CN 32176616 49 [(2,3),(67,1),(173,1),(347,1)] (CN 29495231 53 [(29495231,1)] (CN 29495230 52 [(2,1),(5,1),(2949523,1)] CL CL) CL) (CN 35394273 50 [(3,3),(1310899,1)] (CN 35394272 49 [(2,5),(17,1),(65063,1)] CL CL) CL)) (CN 35394277 54 [(59,1),(263,1),(2281,1)] (CN 35394276 53 [(2,2),(3,1),(2949523,1)] (CN 35394275 52 [(5,2),(7,1),(41,1),(4933,1)] CL CL) CL) (CN 39326970 49 [(2,1),(3,1),(5,1),(1310899,1)] (CN 35394278 55 [(2,1),(17697139,1)] CL CL) CL))) (CN 44242843 51 [(44242843,1)] (CN 39326974 53 [(2,1),(19663487,1)] (CN 39326973 52 [(3,1),(7,1),(1872713,1)] (CN 39326972 51 [(2,2),(31,1),(239,1),(1327,1)] CL CL) CL) (CN 44242842 50 [(2,1),(3,1),(7,1),(1053401,1)] (CN 39326975 54 [(5,2),(1573079,1)] CL CL) CL)) (CN 44242846 54 [(2,1),(23,1),(827,1),(1163,1)] (CN 44242845 53 [(3,1),(5,1),(2949523,1)] (CN 44242844 52 [(2,2),(79,1),(140009,1)] CL CL) CL) (CN 50563251 50 [(3,3),(1872713,1)] (CN 44242847 55 [(11,1),(67,1),(173,1),(347,1)] CL CL) CL))))) (CN 117980922 54 [(2,1),(3,1),(19663487,1)] (CN 70788554 54 [(2,1),(59,1),(263,1),(2281,1)] (CN 58990461 54 [(3,1),(19663487,1)] (CN 58990458 51 [(2,1),(3,1),(31,1),(239,1),(1327,1)] (CN 50563254 53 [(2,1),(3,1),(7,1),(1203887,1)] (CN 50563253 52 [(13,1),(17,1),(228793,1)] CL CL) CL) (CN 58990460 53 [(2,2),(5,1),(2949523,1)] (CN 58990459 52 [(11,1),(17,1),(19,1),(16603,1)] CL CL) CL)) (CN 70788551 51 [(70788551,1)] (CN 58990463 56 [(7,2),(1203887,1)] (CN 58990462 55 [(2,1),(29495231,1)] CL CL) CL) (CN 70788553 53 [(11,1),(89,1),(72307,1)] (CN 70788552 52 [(2,3),(3,1),(2949523,1)] CL CL) CL))) (CN 88485692 55 [(2,2),(23,1),(827,1),(1163,1)] (CN 88485689 52 [(307,1),(288227,1)] (CN 70788556 56 [(2,2),(17697139,1)] (CN 70788555 55 [(3,2),(5,1),(1573079,1)] CL CL) CL) (CN 88485691 54 [(7,1),(163,1),(77551,1)] (CN 88485690 53 [(2,1),(3,1),(5,1),(2949523,1)] CL CL) CL)) (CN 88485695 58 [(5,1),(17697139,1)] (CN 88485694 57 [(2,1),(11,1),(67,1),(173,1),(347,1)] (CN 88485693 56 [(3,1),(29495231,1)] CL CL) CL) (CN 117980921 53 [(73,1),(577,1),(2801,1)] (CN 117980920 52 [(2,3),(5,1),(2949523,1)] CL CL) CL)))) (CN 176971390 60 [(2,1),(5,1),(17697139,1)] (CN 176971384 54 [(2,3),(23,1),(827,1),(1163,1)] (CN 117980925 57 [(3,1),(5,2),(1573079,1)] (CN 117980924 56 [(2,2),(29495231,1)] (CN 117980923 55 [(117980923,1)] CL CL) CL) (CN 117980927 59 [(113,1),(1044079,1)] (CN 117980926 58 [(2,1),(7,2),(1203887,1)] CL CL) CL)) (CN 176971387 57 [(176971387,1)] (CN 176971386 56 [(2,1),(3,1),(29495231,1)] (CN 176971385 55 [(5,1),(59,1),(263,1),(2281,1)] CL CL) CL) (CN 176971389 59 [(3,1),(7,2),(1203887,1)] (CN 176971388 58 [(2,2),(11,1),(67,1),(173,1),(347,1)] CL CL) CL))) (CN 353942778 59 [(2,1),(3,1),(7,2),(1203887,1)] (CN 353942775 56 [(3,2),(5,2),(1573079,1)] (CN 353942774 55 [(2,1),(176971387,1)] (CN 176971391 61 [(9629,1),(18379,1)] CL CL) CL) (CN 353942777 58 [(37,1),(127,1),(75323,1)] (CN 353942776 57 [(2,3),(11,1),(67,1),(173,1),(347,1)] CL CL) CL)) (CN 353942781 62 [(3,1),(113,1),(1044079,1)] (CN 353942780 61 [(2,2),(5,1),(17697139,1)] (CN 353942779 60 [(31,1),(11417509,1)] CL CL) CL) (CN 353942782 63 [(2,1),(9629,1),(18379,1)] CL CL)))))))

def certTree : CertTree :=
  (CN 22619 29 [(22619,1)] (CN 2139 23 [(3,1),(23,1),(31,1)] (CN 616 20 [(2,3),(7,1),(11,1)] (CN 275 17 [(5,2),(11,1)] certT0 certT1) (CN 1163 23 [(1163,1)] certT2 certT3)) (CN 6824 26 [(2,3),(853,1)] (CN 3980 24 [(2,2),(5,1),(199,1)] certT4 certT5) (CN 12923 27 [(12923,1)] certT6 certT7))) (CN 263349 37 [(3,2),(29,1),(1009,1)] (CN 69605 34 [(5,1),(13921,1)] (CN 40020 31 [(2,2),(3,1),(5,1),(23,1),(29,1)] certT8 certT9) (CN 138908 34 [(2,2),(7,1),(11,2),(41,1)] certT10 certT11)) (CN 1415769 40 [(3,1),(471923,1)] (CN 526699 39 [(19,2),(1459,1)] certT12 certT13) (CN 5708754 46 [(2,1),(3,2),(239,1),(1327,1)] certT14 certT15))))

set_option maxHeartbeats 4000000 in
lemma primeT0_ok : checkPrimeTree primeTree primeT0 = true := rfl

set_option maxHeartbeats 4000000 in
lemma primeT1_ok : checkPrimeTree primeTree primeT1 = true := rfl

set_option maxHeartbeats 4000000 in
lemma primeT2_ok : checkPrimeTree primeTree primeT2 = true := rfl

set_option maxHeartbeats 4000000 in
lemma primeT3_ok : checkPrimeTree primeTree primeT3 = true := rfl

lemma primeTree_ok : checkPrimeTree primeTree primeTree = true := by
  conv_lhs => rhs; unfold primeTree
  simp only [checkPrimeTree, primeT0_ok, primeT1_ok, primeT2_ok, primeT3_ok, Bool.and_true]
  rfl

set_option maxHeartbeats 4000000 in
lemma certT0_ok : checkCertTree certTree primeTree certT0 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT1_ok : checkCertTree certTree primeTree certT1 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT2_ok : checkCertTree certTree primeTree certT2 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT3_ok : checkCertTree certTree primeTree certT3 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT4_ok : checkCertTree certTree primeTree certT4 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT5_ok : checkCertTree certTree primeTree certT5 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT6_ok : checkCertTree certTree primeTree certT6 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT7_ok : checkCertTree certTree primeTree certT7 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT8_ok : checkCertTree certTree primeTree certT8 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT9_ok : checkCertTree certTree primeTree certT9 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT10_ok : checkCertTree certTree primeTree certT10 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT11_ok : checkCertTree certTree primeTree certT11 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT12_ok : checkCertTree certTree primeTree certT12 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT13_ok : checkCertTree certTree primeTree certT13 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT14_ok : checkCertTree certTree primeTree certT14 = true := rfl

set_option maxHeartbeats 4000000 in
lemma certT15_ok : checkCertTree certTree primeTree certT15 = true := rfl

lemma certTree_ok : checkCertTree certTree primeTree certTree = true := by
  conv_lhs => rhs; unfold certTree
  simp only [checkCertTree, certT0_ok, certT1_ok, certT2_ok, certT3_ok, certT4_ok, certT5_ok, certT6_ok, certT7_ok, certT8_ok, certT9_ok, certT10_ok, certT11_ok, certT12_ok, certT13_ok, certT14_ok, certT15_ok, Bool.and_true]
  rfl


def expr2 : Expr := .add .one .one
def expr3 : Expr := .add (.add .one .one) .one
def expr6 : Expr := .mul expr2 expr3
def expr9 : Expr := .mul expr3 expr3
def expr37 : Expr := .add (.mul (.mul expr2 expr2) expr9) .one
def expr81 : Expr := .mul expr9 expr9
def expr3_10 : Expr := .mul (.mul expr81 expr81) expr9

def expr353942783 : Expr :=
  .add expr6 (.mul expr37 (.add (.add (.mul expr81 (.add (.mul expr2 expr3_10) .one)) .one) .one))

lemma expr353942783_val : expr353942783.value = 353942783 := rfl
lemma expr353942783_cost : expr353942783.cost = 63 := rfl

lemma bound_353942782 : 63 ≤ boundCert certTree 353942782 := by decide
lemma mem_353942783 : memPrimeTree primeTree 353942783 = true := rfl

end OMA.P_oeis_a189124

theorem OMA.solution : type_of% @OMA.S_oeis_a189124.main := by
  by_contra hneg
  have h63 : 63 ≤ complexity 353942782 :=
    Nat.le_trans OMA.P_oeis_a189124.bound_353942782
      (OMA.P_oeis_a189124.certTree_sound hneg OMA.P_oeis_a189124.certTree
        OMA.P_oeis_a189124.primeTree OMA.P_oeis_a189124.primeTree_ok
        OMA.P_oeis_a189124.certTree_ok 353942782 (by decide))
  have hle63 : complexity 353942783 ≤ 63 := by
    rw [← OMA.P_oeis_a189124.expr353942783_val, ← OMA.P_oeis_a189124.expr353942783_cost]
    exact OMA.P_oeis_a189124.complexity_le_of_expr OMA.P_oeis_a189124.expr353942783
  have hprime : Nat.Prime 353942783 :=
    OMA.P_oeis_a189124.primeTree_sound OMA.P_oeis_a189124.primeTree
      OMA.P_oeis_a189124.primeTree_ok 353942783 OMA.P_oeis_a189124.mem_353942783
  apply hneg
  refine ⟨353942783, by decide, ?_, ?_⟩
  · change complexity 353942783 < complexity 353942782 + 1
    omega
  intro x y hx hy hxy
  rcases hprime.eq_one_or_self_of_dvd x ⟨y, hxy.symm⟩ with rfl | rfl
  · rw [Nat.one_mul] at hxy
    subst hxy
    have hc1 := OMA.P_oeis_a189124.complexity_pos 1 (by decide)
    omega
  · have hy1 : y = 1 := by nlinarith
    subst hy1
    have hc1 := OMA.P_oeis_a189124.complexity_pos 1 (by decide)
    omega
