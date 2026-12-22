import OMAReductions.R_arxiv_2609_15591_R1_H2_R1_H2_R1


open OMA.S_arxiv_2609_15591
namespace Catalogue

def bits : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (bits l)

-- Extract the ten bits at spacing twelve and sum them modulo fifteen.
def weigh (x : ℕ) := Nat.mod (Nat.land (Nat.mul x 634134936313486520338360567809) 324597801168477624640734324854785) 15

def pop (n x : ℕ) := weigh (Nat.mod x (Nat.shiftLeft 1 n))

def mark (m i : ℕ) := Nat.shiftRight m (Nat.mul 10 i)

def coded (n d m : ℕ) (rows : List ℕ) : ℕ → ℕ → ℕ := fun i j =>
  let c := Nat.land (rows[i]?.getD 0) (rows[j]?.getD 0)
  Nat.sub (Nat.add (if Nat.beq i j then Nat.add 28 (Nat.mul 4 d) else 32)
    (Nat.mul 2 (pop n (Nat.land c (Nat.xor (mark m i) (mark m j)))))) (pop n c)

-- With offset b the encoded entry is b plus the actual matrix entry.
-- The next offset is twice the square of b.
def pivot (k b : ℕ) (m : ℕ → ℕ → ℕ) (i j : ℕ) :=
 let p := Nat.sub (m k k) b
 let x := m k i
 let y := m k j
 Nat.sub (Nat.add (Nat.mul p (m i j)) (Nat.mul b (Nat.add (Nat.add x y) b))) (Nat.add (Nat.mul p b) (Nat.mul x y))

def ps : ℕ → ℕ → (ℕ → ℕ → ℕ) → Bool
  | 0, _, _ => true
  | n+1,b,m => Nat.ble (Nat.succ b) (m n n) && ps n (Nat.mul 2 (Nat.mul b b)) (pivot n b m)

-- Symmetric masks stored in ten-bit rows.
def masks : List ℕ := [70574705774502195734828676746,
  469992036089020704796588107410,
  154863458607729257500361504406,
  88032856484259237663849870268,
  64521698442325670682977191178]

def pass (n d : ℕ) (rows : List ℕ) :=
  masks.any fun m => ps n 32 (coded n d m rows)

def invert (rows : List ℕ) := (List.range 10).map fun i =>
  Nat.xor (rows[i]?.getD 0) (Nat.xor 1023 (Nat.shiftLeft 1 i))

-- At order ten we reuse the enumerations of degrees three and four for their complements.
def finish (n d : ℕ) (rows : List ℕ) :=
  pass n d rows.reverse &&
    (if n = 10 ∧ d ≤ 4 then pass n (9-d) (invert rows.reverse) else true)

abbrev Row := List Bool

-- Equal histories form blocks. After a zero the next bit in the same block must be zero.
def branch (d k : ℕ) : List Row → ℕ → Option Row → (Row → List Row → Bool) → Bool
  | [], t, _, f => if t = 0 then f [] [] else true
  | r :: rs, t, prev, f =>
    let a := r.countP id
    (if (Nat.ble t rs.length && Nat.ble d (a + k)) then
      branch d k rs t (some r) fun x y => f (false :: x) ((r ++ [false]) :: y)
     else true) &&
    (if (Nat.ble 1 t && Nat.ble (a+1) d && !(prev == some r)) then
      branch d k rs (t-1) none fun x y => f (true :: x) ((r ++ [true]) :: y)
     else true)

def has (x i : ℕ) := !(Nat.beq (Nat.land x (Nat.shiftLeft 1 i)) 0)

def compatible (n a x : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | y :: ys, k =>
    (if has x (k-1) then Nat.ble (pop n (Nat.land x y)) a else true) &&
      compatible n a x ys (k-1)

def scan (n d : ℕ) : ℕ → List Row → List ℕ → ℕ → Bool
  | 0, _, rows, _ => finish n d rows
  | _+1, [], _, _ => false
  | k+1, r :: rs, rows, a =>
    branch d (k-1) rs (d-r.countP id) none fun tail next =>
      let x := bits (r ++ false :: tail)
      let b := if rows.length = 1 then pop n (Nat.land x (rows.headD 0)) else a
      if compatible n b x rows rows.length then scan n d k next (x :: rows) b else true

def run (n d : ℕ) := scan n d n (List.replicate n []) [] 0

def slow : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => Nat.add (slow n (Nat.shiftRight x 1)) (Nat.mod x 2)

def inner (n r s a b : ℕ) : ℤ :=
  let c := Nat.land r s
  (pop n c : ℤ) - ↑(Nat.mul 2 (pop n (Nat.land c (Nat.xor a b))))

abbrev Mat := ℕ → ℕ → ℤ

def gram (n d m : ℕ) (rows : List ℕ) : Mat := fun i j =>
  (if i = j then 4*((d : ℤ)-1) else 0) -
    inner n (rows[i]?.getD 0) (rows[j]?.getD 0) (mark m i) (mark m j)

def schur (k : ℕ) (M : Mat) : Mat := fun i j =>
  Int.sub (Int.mul (M k k) (M i j)) (Int.mul (M i k) (M k j))

def test : ℕ → Mat → Bool
  | 0, _ => true
  | n+1, M => decide (0 < M n n) && test n (schur n M)

noncomputable def form (n : ℕ) (M : Mat) (x : Fin n → ℝ) :=
  ∑ i : Fin n, ∑ j : Fin n, x i * (M i j : ℝ) * x j

theorem positive (n : ℕ) (M : Mat) (hs : ∀ i j, M i j = M j i)
    (ht : test n M) (x : Fin n → ℝ) : 0 ≤ form n M x := by
  induction n generalizing M with
  | zero => simp [form]
  | succ n ih =>
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hp : (0 : ℝ) < M n n := by exact_mod_cast ht.1
    let y : Fin n → ℝ := fun i => x i.castSucc
    let s := ∑ i, y i * (M i n : ℝ)
    let z := x (Fin.last n)
    have h := ih (schur n M) (by
      intro i j
      change M n n * M i j - M i n * M n j = M n n * M j i - M j n * M n i
      rw [hs i j, hs n j, hs n i, mul_comm (M i n)]) ht.2 y
    have he : form n (schur n M) y = M n n * form n M y - s*s := by
      unfold form
      dsimp [s]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change y i * ((↑(M n n * M i j - M i n * M n j : ℤ)) : ℝ) * y j = _
      rw [hs n j]
      push_cast
      ring
    have hf : form (n+1) M x = form n M y + s*z + (s*z + z*M n n*z) := by
      unfold form
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      rw [Finset.sum_add_distrib]
      dsimp [s, z, y]
      rw [Finset.sum_mul]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      rw [hs n i]
      ring
    rw [he] at h
    rw [hf]
    apply nonneg_of_mul_nonneg_right _ hp
    nlinarith only [h, sq_nonneg (s + M n n*z)]

theorem slow_eq (n x : ℕ) :
    (slow n x : ℝ) = ∑ i : Fin n, ((x.testBit i).toNat : ℝ) := by
  induction n generalizing x with
  | zero => simp [slow]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change (↑(slow n (x >>> 1) + x % 2) : ℝ) = _
    rw [Nat.cast_add, ih, add_comm]
    simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_shiftRight, add_comm 1]
    have h : x % 2 = (x.testBit 0).toNat := by
      rw [Nat.testBit_zero]
      by_cases hh : x % 2 = 1 <;> simp [hh]
      omega
    rw [h]

theorem bit_eq (r : Row) (i : ℕ) (hi : i < r.length) :
    (bits r).testBit i = r[i] := by
  induction r generalizing i with
  | nil => simp at hi
  | cons a r ih =>
    cases i with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i => rw [bits, Nat.testBit_bit_succ, List.getElem_cons_succ, ih]

theorem weigh_spec :
    (List.range 1024).all (fun x => Nat.beq (weigh x) (slow 10 x)) = true := by
  decide +kernel

theorem pop_eq (n x : ℕ) (hn : n ≤ 10) :
    (pop n x : ℝ) = ∑ i : Fin n, ((x.testBit i).toNat : ℝ) := by
  have hx : x % 2^n < 1024 := (Nat.mod_lt x (by positivity : 0 < 2^n)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have he := List.all_eq_true.mp weigh_spec _ (List.mem_range.mpr hx)
  rw [Nat.beq_eq] at he
  change (↑(weigh (x % (1 <<< n))) : ℝ) = _
  rw [Nat.shiftLeft_eq, one_mul, he, slow_eq, Fin.sum_univ_eq_sum_range
    (fun i => (↑(((x % 2^n).testBit i).toNat) : ℝ)), Fin.sum_univ_eq_sum_range
    (fun i => (↑((x.testBit i).toNat) : ℝ))]
  simp only [Nat.testBit_mod_two_pow]
  rw [← Finset.sum_subset (Finset.range_mono hn) (by
    intro i _ hi
    simp [Finset.mem_range] at hi
    simp [Nat.not_lt.mpr hi])]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

theorem ps_ok (n b : ℕ) (m : ℕ → ℕ → ℕ) (M : Mat)
    (hs : ∀ i j, M i j = M j i)
    (hb : ∀ i j, |M i j| ≤ (b : ℤ))
    (he : ∀ i j, (m i j : ℤ) = M i j + b)
    (ht : ps n b m) : test n M := by
  induction n generalizing b m M with
  | zero => rfl
  | succ n ih =>
    simp only [ps, Bool.and_eq_true, Nat.ble_eq] at ht
    have h := he n n
    have hp : 0 < M n n := by omega
    let B := 2*(b*b)
    have hB (i j : ℕ) : |schur n M i j| ≤ (B : ℤ) := by
      change |M n n * M i j - M i n * M n j| ≤ _
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      unfold B
      push_cast
      rw [two_mul]
      exact add_le_add (mul_le_mul (hb _ _) (hb _ _) (abs_nonneg _) (by positivity))
        (mul_le_mul (hb _ _) (hb _ _) (abs_nonneg _) (by positivity))
    rw [test, Bool.and_eq_true]
    refine ⟨decide_eq_true hp, ih B (pivot n b m) (schur n M) ?_ hB ?_ ht.2⟩
    · intro i j
      change M n n * M i j - M i n * M n j = M n n * M j i - M j n * M n i
      rw [hs i j, hs n j, hs n i, mul_comm (M i n)]
    intro i j
    let p := m n n - b
    let x := p*m i j + b*(m n i + m n j + b)
    let y := p*b + m n i*m n j
    have hp' : (p : ℤ) = M n n := by unfold p; omega
    have hh : (x : ℤ) - y = schur n M i j + B := by
      unfold x y B
      change _ = (M n n * M i j - M i n * M n j) + _
      push_cast
      rw [hp', he, he, he, hs i n]
      ring
    have hv := (abs_le.mp (hB i j)).1
    change (↑(x-y) : ℤ) = _
    rw [Nat.cast_sub (by omega : y ≤ x), hh]

theorem pop_le (n x : ℕ) : pop n x ≤ 14 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 15))

theorem coded_ok (n d m : ℕ) (r : List ℕ) (hd : 3 ≤ d) (hu : d ≤ 9)
    (ht : ps n 32 (coded n d m r)) : test n (gram n d m r) := by
  have he (i j : ℕ) : |gram n d m r i j| ≤ ((32 : ℕ) : ℤ) ∧
      (coded n d m r i j : ℤ) = gram n d m r i j + (32 : ℕ) := by
    let c := Nat.land (r[i]?.getD 0) (r[j]?.getD 0)
    let t := pop n (Nat.land c (Nat.xor (mark m i) (mark m j)))
    have h1 := pop_le n c
    have h2 : t ≤ 14 := pop_le _ _
    change |(if i = j then 4*((d:ℤ)-1) else 0) - ((pop n c : ℤ) - ↑(2*t))| ≤ _ ∧
      (↑(((if Nat.beq i j then 28+4*d else 32) + 2*t) - pop n c) : ℤ) =
      (if i = j then 4*((d:ℤ)-1) else 0) - ((pop n c : ℤ) - ↑(2*t)) + _
    rw [abs_le]
    simp only [Nat.beq_eq]
    by_cases h : i = j
    · have h0 : t = 0 := by
        change pop n (c &&& (mark m i ^^^ mark m j)) = 0
        rw [h, Nat.xor_self, Nat.and_zero]
        change weigh (0 % (1 <<< n)) = 0
        rw [Nat.zero_mod]
        rfl
      simp only [h, if_true]
      omega
    · simp only [h, if_false]
      omega
  apply ps_ok n 32 _ _ _ (fun i j => (he i j).1) (fun i j => (he i j).2) ht
  intro i j
  unfold gram inner
  simp only [eq_comm (a := i) (b := j)]
  have h (a b : ℕ) : Nat.land a b = Nat.land b a := Nat.and_comm _ _
  have hx (a b : ℕ) : Nat.xor a b = Nat.xor b a := Nat.xor_comm _ _
  rw [h (r[i]?.getD 0), hx]

def sg (b : Bool) : ℝ := if b then -1 else 1

theorem inner_eq (n r s a b : ℕ) (hn : n ≤ 10) :
    (inner n r s a b : ℝ) = ∑ i : Fin n,
      (if r.testBit i then sg (a.testBit i) else 0) *
      (if s.testBit i then sg (b.testBit i) else 0) := by
  change ((↑((pop n (r &&& s) : ℤ) - ↑(2 * pop n ((r &&& s) &&& (a ^^^ b)))) : ℝ)) = _
  push_cast
  rw [pop_eq _ _ hn, pop_eq _ _ hn, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases r.testBit i <;> cases s.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
    norm_num [sg]

def signsOK (m : ℕ) : Bool :=
  (List.range 10).all fun i => (List.range 10).all fun j =>
    (mark m i).testBit j == (mark m j).testBit i

theorem signs_ok : masks.all signsOK = true := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def edge (u v : V) := decide (G.Adj u v)

def row (l : List V) (u : V) := l.map (edge G u)

def enc (l : List V) (u : V) := bits (row G l u)

def Full (l : List V) := l.Nodup ∧ ∀ v, v ∈ l

noncomputable def labeling (l : List V) (h : Full l) : Fin l.length ≃ V :=
  Equiv.ofBijective l.get ⟨List.nodup_iff_injective_get.mp h.1,
    fun v => List.mem_iff_get.mp (h.2 v)⟩

omit [Fintype V] [DecidableEq V] in
theorem enc_eq (l : List V) (u : V) (i : Fin l.length) :
    (enc G l u).testBit i = edge G u (l.get i) := by
  unfold enc row
  rw [bit_eq _ _ (by simp), List.getElem_map]
  rfl

theorem eigen (d : ℕ) (A : Matrix V V ℝ) (M : Mat) {n : ℕ} (e : Fin n ≃ V)
    (ht : test n M) (hs : ∀ i j, M i j = M j i)
    (hm : ∀ i j : Fin n, (M i j : ℝ) =
      (if i = j then 4*((d : ℝ)-1) else 0) - (A*A) (e i) (e j))
    (ν : ℝ) (hν : Module.End.HasEigenvalue ((Matrix.toLin' A)^2) ν) :
    ν ≤ 4*((d : ℝ)-1) := by
  obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
  have hn := (Module.End.hasEigenvector_iff.mp hx).2
  have hv : (A*A).mulVec x = ν • x := by
    rw [← Matrix.mulVec_mulVec]
    simpa only [pow_two, Module.End.mul_apply, Matrix.toLin'_apply] using hx.apply_eq_smul
  have hp : 0 < ∑ i : Fin n, x (e i) ^ 2 := by
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨e.symm v, Finset.mem_univ _,
      by rw [e.apply_symm_apply]; exact sq_pos_of_ne_zero hv⟩
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ hp
  refine (positive n M hs ht (x ∘ e)).trans_eq ?_
  unfold form
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hm, Function.comp_apply, mul_sub, sub_mul, Finset.sum_sub_distrib,
    mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    mul_assoc, ← Finset.mul_sum]
  rw [e.sum_comp (fun j => (A*A) (e i) j * x j)]
  change _ - _ * ((A*A).mulVec x (e i)) = _
  rw [hv, Pi.smul_apply, smul_eq_mul]
  ring

def Goal (d : ℕ) := ∃ σ : V → V → ℝ, IsSigning G σ ∧ ∀ ν : ℝ,
  Module.End.HasEigenvalue ((Matrix.toLin' (signedAdj G σ))^2) ν → ν ≤ 4*((d:ℝ)-1)

theorem finish_sound (d : ℕ) (hd : 3 ≤ d) (hu : d ≤ 9) (l : List V) (hl : Full l) (hn : l.length ≤ 10)
    (rows : List ℕ)
    (access : ∀ i j : Fin l.length, (rows[i.val]?.getD 0).testBit j = edge G (l.get i) (l.get j))
    (ht : pass l.length d rows) : Goal G d := by
  unfold pass at ht
  rw [List.any_eq_true] at ht
  obtain ⟨m, hm, ht⟩ := ht
  let e := labeling l hl
  let σ : V → V → ℝ := fun u v => sg ((mark m (e.symm u)).testBit (e.symm v))
  have sym (u v : V) : σ u v = σ v u := by
    have hu := (e.symm u).isLt.trans_le hn
    have hv := (e.symm v).isLt.trans_le hn
    have h := List.all_eq_true.mp signs_ok m hm
    unfold signsOK at h
    exact congrArg sg (eq_of_beq (List.all_eq_true.mp
      (List.all_eq_true.mp h _ (List.mem_range.mpr hu)) _ (List.mem_range.mpr hv)))
  refine ⟨σ, ⟨sym, fun u v _ => ?_⟩, ?_⟩
  · simp only [σ, sg]
    split <;> simp
  let A := signedAdj G σ
  have asy (u v : V) : A u v = A v u := by
    simp only [A, signedAdj, Matrix.of_apply, sym u v, G.adj_comm (u := u) (v := v)]
  apply eigen d A _ e (coded_ok _ _ _ _ hd hu ht)
  · intro i j
    unfold gram inner
    simp only [eq_comm (a := i) (b := j)]
    have h (a b : ℕ) : Nat.land a b = Nat.land b a := Nat.and_comm _ _
    have hx (a b : ℕ) : Nat.xor a b = Nat.xor b a := Nat.xor_comm _ _
    rw [h (rows[i]?.getD 0), hx]
  intro i j
  unfold gram
  rw [Int.cast_sub, inner_eq _ _ _ _ _ hn, Matrix.mul_apply,
    ← e.sum_comp (fun k => A (e i) k * A k (e j))]
  congr 1
  · simp [Fin.val_inj]
  apply Finset.sum_congr rfl
  intro k _
  rw [asy (e k), access i k, access j k]
  change (if edge G (e i) (e k) then _ else _) * (if edge G (e j) (e k) then _ else _) = _
  simp [A, signedAdj, edge, σ]

def common (u v : V) := (G.neighborFinset u ∩ G.neighborFinset v).card

theorem common_eq (l : List V) (hl : Full l) (hn : l.length ≤ 10) (u v : V) :
    pop l.length (Nat.land (enc G l u) (enc G l v)) = common G u v := by
  let e := labeling l hl
  have he : G.neighborFinset u ∩ G.neighborFinset v =
      Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w) := by ext; simp
  unfold common
  rw [he, Finset.card_filter]
  apply Nat.cast_injective (R := ℝ)
  rw [pop_eq _ _ hn, Nat.cast_sum, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  change (↑(((enc G l u &&& enc G l v).testBit i).toNat) : ℝ) = _
  rw [Nat.testBit_and, enc_eq, enc_eq]
  change (↑((edge G u (e i) && edge G v (e i)).toNat) : ℝ) = _
  by_cases hu : G.Adj u (e i) <;> by_cases hv : G.Adj v (e i) <;> simp [edge, hu, hv]

theorem count_eq {d : ℕ} (hr : G.IsRegularOfDegree d) {l : List V} (hl : Full l) (u : V) :
    (row G l u).countP id = d := by
  have he : l.toFinset = Finset.univ := by ext v; simp [hl.2 v]
  unfold row
  rw [List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hl.1.filter _), List.toFinset_filter, he,
    ← hr.degree_eq u, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext
  simp [edge]

def Best (a : ℕ) (l : List V) := ∃ u v q, l = u :: v :: q ∧ G.Adj u v ∧ common G v u = a

def Ordered (l : List V) := ∀ p u t v w q, l = p ++ u :: (t ++ v :: w :: q) →
  row G p v = row G p w → edge G u v = false → edge G u w = false

-- Maximise the adjacency rows lexicographically after fixing the maximum edge score.
theorem choose_order {d : ℕ} (hd : 3 ≤ d) (hr : G.IsRegularOfDegree d) (v₀ : V) :
    ∃ a l, Full l ∧ Best G a l ∧ Ordered G l ∧
      ∀ u v, G.Adj u v → common G u v ≤ a := by
  classical
  have he : 0 < (G.neighborFinset v₀).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hr.degree_eq]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp he
  let s := (Finset.univ : Finset (V × V)).filter fun z => G.Adj z.1 z.2
  obtain ⟨⟨v,u⟩, huv, hmax⟩ := Finset.exists_max_image s
    (fun z => common G z.1 z.2) ⟨(v₀,w), by simpa [s] using hw⟩
  have h : G.Adj v u := (Finset.mem_filter.mp huv).2
  let a := common G v u
  let r := (Finset.univ : Finset V).toList
  have hperm := (List.perm_cons_erase (show u ∈ r by simp [r])).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne h.ne).mpr (show v ∈ r by simp [r]))).cons u)
  let c := r.permutations.toFinset.filter (Best G a)
  have hc : c.Nonempty := ⟨_, Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr hperm.symm), u, v, _, rfl, h.symm, rfl⟩⟩
  obtain ⟨l,hl,hm⟩ := Finset.exists_max_image c (fun l => l.map (row G l)) hc
  obtain ⟨hp,hb⟩ := Finset.mem_filter.mp hl
  have hlr := List.mem_permutations.mp (List.mem_toFinset.mp hp)
  refine ⟨a,l,⟨hlr.nodup_iff.mpr (Finset.nodup_toList _), fun x => hlr.mem_iff.mpr (by simp [r])⟩,
    hb, ?_, fun x y hxy => hmax (x,y) (by simp [s,hxy])⟩
  intro p x t y z q eq hy hx
  subst l
  by_contra! hz
  let l := p ++ x :: (t ++ y :: z :: q)
  let l' := p ++ x :: (t ++ z :: y :: q)
  have hb' : Best G a l' := by
    cases p with
    | cons b p =>
      obtain ⟨i,j,k,hk,hij,ha⟩ := hb
      cases p <;> simp at hk <;> obtain ⟨rfl,rfl,rfl⟩ := hk <;> exact ⟨_,_,_,rfl,hij,ha⟩
    | nil =>
      obtain ⟨i,j,k,hk,hij,ha⟩ := hb
      cases t with
      | nil =>
        simp at hk
        obtain ⟨rfl,rfl,rfl⟩ := hk
        simp [edge,hij] at hx
      | cons b t =>
        simp at hk
        obtain ⟨rfl,rfl,rfl⟩ := hk
        exact ⟨_,_,_,rfl,hij,ha⟩
  have hp' : l'.Perm l := List.Perm.append_left p
    (((List.Perm.swap y z q).append_left t).cons x)
  have hle : l'.map (row G l') ≤ l.map (row G l) :=
    hm l' (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (List.mem_permutations.mpr (hp'.trans hlr)), hb'⟩)
  have hsame : p.map (row G l) = p.map (row G l') := by
    apply List.map_eq_map_iff.mpr
    intro b hbp
    have hh := List.map_eq_map_iff.mp hy b hbp
    have hby : edge G b y = edge G b z := by
      simpa only [edge, G.adj_comm (u := y) (v := b), G.adj_comm (u := z) (v := b)] using hh
    simp [row,l,l',hby]
  apply (not_lt_of_ge hle)
  change (p ++ _).map (row G l) < (p ++ _).map (row G l')
  rw [List.map_append, List.map_append, hsame, List.map_cons, List.map_cons]
  apply List.Lex.append_left
  apply List.Lex.rel
  have hz' : edge G x z = true := by simpa using hz
  simp only [row,l,l',List.map_append,List.map_cons,hx,hz']
  apply List.Lex.append_left
  apply List.Lex.cons
  apply List.Lex.append_left
  exact List.Lex.rel (by decide)

omit [Fintype V] [DecidableEq V] in
theorem branch_sound (d k : ℕ) (p : List V) (u : V) (q : List V)
    (prev : Option Row) (f : Row → List Row → Bool)
    (hp : ∀ v vs, q = v :: vs → prev = some (row G p v) → edge G u v = false)
    (ho : ∀ t v w s, q = t ++ v :: w :: s →
      row G p v = row G p w → edge G u v = false → edge G u w = false)
    (hb : ∀ v ∈ q, if edge G u v then (row G p v).countP id < d
      else d ≤ (row G p v).countP id + k)
    (ht : branch d k (q.map (row G p)) ((row G q u).countP id) prev f) :
    f (row G q u) (q.map (row G (p ++ [u]))) := by
  induction q generalizing prev f with
  | nil => simpa [row,branch] using ht
  | cons v q ih =>
    have hv := hb v (by simp)
    have hq := fun w (hw : w ∈ q) => hb w (List.mem_cons_of_mem _ hw)
    have horder := fun t x y s (he : q = t ++ x :: y :: s) =>
      ho (v :: t) x y s (by rw [he]; rfl)
    have hr : row G (v :: q) u = edge G u v :: row G q u := rfl
    have hu : row G (p ++ [u]) v = row G p v ++ [edge G u v] := by
      simp [row, edge, G.adj_comm (u := v) (v := u)]
    rw [List.map_cons, hr, List.countP_cons, branch, Bool.and_eq_true] at ht
    rw [hr, List.map_cons, hu]
    cases he : edge G u v with
    | false =>
      simp only [he, Bool.false_eq_true, if_false] at hv
      have hlen : (row G q u).countP id ≤ (q.map (row G p)).length := by
        simpa [row] using (List.countP_le_length (l := row G q u) (p := id))
      have h := ht.1
      simp only [Bool.and_eq_true, Nat.ble_eq, he, id_eq, Bool.false_eq_true, if_false, add_zero, hlen, hv, and_self, if_true] at h
      exact ih (some (row G p v)) (fun x y => f (false :: x) ((row G p v ++ [false]) :: y))
        (fun w ws eq hh => ho [] v w ws (by rw [eq]; rfl) (Option.some.inj hh) he)
        horder hq h
    | true =>
      simp only [he, if_true] at hv
      have hn : prev ≠ some (row G p v) := fun h => by
        have := hp v q rfl h
        simp [he] at this
      have h := ht.2
      have hv' : (row G p v).countP id + 1 ≤ d := hv
      simp [he, Nat.ble_eq, hv', hn] at h
      exact ih none (fun x y => f (true :: x) ((row G p v ++ [true]) :: y))
        (by simp) horder hq h

theorem bounds {d : ℕ} (hr : G.IsRegularOfDegree d) (p : List V) (u : V) (q : List V)
    (hl : Full (p ++ u :: q)) (v : V) (hv : v ∈ q) :
    if edge G u v then (row G p v).countP id < d
    else d ≤ (row G p v).countP id + (q.length-1) := by
  have hc := count_eq G hr hl v
  have hlt : (row G q v).countP id < q.length := by
    rw [show q.length = (row G q v).length by simp [row]]
    exact List.countP_lt_length_iff.mpr ⟨edge G v v, List.mem_map.mpr ⟨v,hv,rfl⟩,
      by simp [edge]⟩
  have hrw : row G (p ++ u :: q) v = row G p v ++ edge G u v :: row G q v := by
    simp [row,edge,G.adj_comm (u := u) (v := v)]
  rw [hrw, List.countP_append, List.countP_cons, id_eq] at hc
  split <;> split at hc <;> first | contradiction | omega

theorem has_eq (x i : ℕ) : has x i = x.testBit i := by
  change (!(Nat.beq (x &&& (1 <<< i)) 0)) = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow]
  cases x.testBit i <;> simp
  apply Bool.eq_false_iff.mpr
  intro h
  rw [Nat.beq_eq] at h
  exact (by positivity : 0 < 2^i).ne' h

theorem compatible_ok (l : List V) (hl : Full l) (hn : l.length ≤ 10) (a : ℕ)
    (hm : ∀ u v, G.Adj u v → common G u v ≤ a)
    (u : V) (p : List V) (s : List V) (he : l = p ++ s) :
    compatible l.length a (enc G l u) (p.map (enc G l)).reverse p.length := by
  induction p using List.reverseRecOn generalizing s with
  | nil => rfl
  | append_singleton p v ih =>
    have he' : l = p ++ v :: s := by simpa using he
    have hbit : (enc G l u).testBit p.length = edge G u v := by
      have h : p.length < l.length := by rw [he']; simp
      have hget : l.get ⟨p.length,h⟩ = v := by
        subst l
        simp
      exact (enc_eq G l u ⟨p.length,h⟩).trans (congrArg (edge G u) hget)
    simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.length_append, List.length_singleton, compatible, Nat.add_sub_cancel,
      has_eq, hbit, Bool.and_eq_true]
    refine ⟨?_, ih (v :: s) he'⟩
    split
    · rename_i h
      rw [Nat.ble_eq, common_eq G l hl hn]
      exact hm u v (of_decide_eq_true h)
    · rfl

theorem scan_sound (d a : ℕ) (hr : G.IsRegularOfDegree d)
    (hm : ∀ u v, G.Adj u v → common G u v ≤ a)
    (l : List V) (hl : Full l) (hn : l.length ≤ 10)
    (hb : Best G a l) (ho : Ordered G l)
    (p q : List V) (he : l = p ++ q) (b : ℕ) (ha : 2 ≤ p.length → b = a)
    (ht : scan l.length d q.length (q.map (row G p)) (p.map (enc G l)).reverse b) :
    finish l.length d (l.map (enc G l)).reverse := by
  induction q generalizing p b with
  | nil =>
    rw [List.append_nil] at he
    subst p
    exact ht
  | cons u q ih =>
    have hl' : Full (p ++ u :: q) := he ▸ hl
    have hrw : row G (p ++ u :: q) u = row G p u ++ false :: row G q u := by
      simp [row,edge]
    have hc := count_eq G hr hl' u
    rw [hrw, List.countP_append, List.countP_cons] at hc
    simp at hc
    have hcnt : d - (row G p u).countP id = (row G q u).countP id := by omega
    rw [List.length_cons, List.map_cons, scan, hcnt] at ht
    have hs := branch_sound G d (q.length-1) p u q none _ (by simp)
      (fun t v w s h => ho p u t v w s (by rw [he,h]))
      (bounds G hr p u q hl') ht
    have hx : bits (row G p u ++ false :: row G q u) = enc G l u := by
      unfold enc
      rw [he,hrw]
    dsimp only at hs
    rw [hx, List.length_reverse, List.length_map] at hs
    let c := if p.length = 1 then
      pop l.length (Nat.land (enc G l u) ((p.map (enc G l)).reverse.headD 0)) else b
    have hca (h : 1 ≤ p.length) : c = a := by
      unfold c
      split
      · rename_i hp
        obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp hp
        obtain ⟨v',u',q',hh,_,hco⟩ := hb
        rw [he] at hh
        simp at hh
        obtain ⟨rfl,rfl,rfl⟩ := hh
        exact (common_eq G l hl hn _ _).trans hco
      · exact ha (by omega)
    have hcomp : compatible l.length c (enc G l u) (p.map (enc G l)).reverse p.length := by
      by_cases h : 1 ≤ p.length
      · rw [hca h]
        exact compatible_ok G l hl hn a hm u p _ he
      · have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [this]
        rfl
    apply ih (p ++ [u]) (by simpa using he) c
    · simp
      intro h
      exact hca (by omega)
    · rw [List.map_append, List.reverse_append]
      rw [if_pos hcomp] at hs
      exact hs

theorem catalogue (n d : ℕ) (hn : n ≤ 10) (hd : 3 ≤ d) (hlt : d < n)
    (k : ℕ) (hk : n*d = 2*k) (h : n = 10 → d ≠ 5 ∧ d ≠ 6) : run n d := by
  have hl : 4 ≤ n := by omega
  by_cases hn' : n = 10
  · obtain ⟨h₁,h₂⟩ := h hn'
    subst n
    interval_cases d <;> first | omega | decide +kernel
  interval_cases n <;> interval_cases d <;> first | omega | decide +kernel

omit [Fintype V] [DecidableEq V] in
theorem access_row (l : List V) (i j : Fin l.length) :
    ((l.map (enc G l))[i.val]?.getD 0).testBit j = edge G (l.get i) (l.get j) := by
  simpa using enc_eq G l (l.get i) j

omit [Fintype V] in
theorem access_inv (l : List V) (hl : Full l) (hn : l.length = 10) (i j : Fin l.length) :
    ((invert (l.map (enc Gᶜ l)))[i.val]?.getD 0).testBit j = edge G (l.get i) (l.get j) := by
  have hi : i.val < 10 := i.isLt.trans_eq hn
  have hj : j.val < 10 := j.isLt.trans_eq hn
  unfold invert
  rw [List.getElem?_map, List.getElem?_range hi]
  change (((l.map (enc Gᶜ l))[i.val]?.getD 0) ^^^ ((2^10-1) ^^^ (1 <<< i.val))).testBit j = _
  rw [Nat.testBit_xor, access_row Gᶜ l i j, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : i = j
  · subst j
    simp [edge,hj]
  · have hne := (List.nodup_iff_injective_get.mp hl.1).ne h
    simp [edge, SimpleGraph.compl_adj, hj, Fin.val_inj, h]
    exact fun he => (hne he).elim

theorem check_order (d : ℕ) (hd : 3 ≤ d) (hr : G.IsRegularOfDegree d)
    (v : V) (hn : Fintype.card V ≤ 10) (hc : Fintype.card V = 10 → d ≠ 5 ∧ d ≠ 6) :
    ∃ l : List V, Full l ∧ l.length = Fintype.card V ∧ finish l.length d (l.map (enc G l)).reverse := by
  obtain ⟨a,l,hl,hb,ho,hm⟩ := choose_order G hd hr v
  have he : l.length = Fintype.card V := by
    simpa using Fintype.card_congr (labeling l hl)
  have hd' : d < Fintype.card V := by
    simpa [hr.degree_eq] using G.degree_lt_card_verts v
  have hev : Fintype.card V * d = 2 * G.edgeFinset.card := by
    simpa [hr.degree_eq] using G.sum_degrees_eq_twice_card_edges
  refine ⟨l,hl,he,?_⟩
  apply scan_sound G d a hr hm l hl (he.trans_le hn) hb ho [] l rfl 0 (by simp)
  have hz : l.map (row G []) = List.replicate l.length [] := List.map_const'
  rw [hz]
  change run l.length d
  rw [he]
  exact catalogue _ _ hn hd hd' _ hev hc

end Catalogue

open Catalogue in
theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R1_H2_R1.H1 := by
  intro d hd V _ _ G _ hn hG _
  obtain ⟨v⟩ := hG.1.nonempty
  have hr := hG.2.1
  have hd' : d < Fintype.card V := by
    simpa [hr.degree_eq] using G.degree_lt_card_verts v
  by_cases hc : Fintype.card V = 10 → d ≠ 5 ∧ d ≠ 6
  · obtain ⟨l,hl,he,ht⟩ := check_order G d hd hr v hn hc
    rw [finish, List.reverse_reverse, Bool.and_eq_true] at ht
    exact finish_sound G d hd (by omega) l hl (he.trans_le hn) _ (access_row G l) ht.1
  · push Not at hc
    obtain ⟨l,hl,he,ht⟩ := check_order Gᶜ (Fintype.card V - 1 - d) (by omega)
      hr.compl v hn (by omega)
    rw [finish, List.reverse_reverse, Bool.and_eq_true, if_pos (by omega)] at ht
    have hh := ht.2
    rw [show 9 - (Fintype.card V - 1 - d) = d by omega] at hh
    exact finish_sound G d hd (by omega) l hl (he.trans_le hn) _ (access_inv G l hl (by omega)) hh