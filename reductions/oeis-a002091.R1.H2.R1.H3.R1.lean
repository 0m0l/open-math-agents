import OMAReductions.R_oeis_a002091_R1_H2_R1

-- Reduction oeis-a002091.R1.H2.R1.H3.R1 of the Lemoine branch k = 5 mod 6
-- Credit: @k-karthik-pai
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/352100
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351545

/- A geometric bit sieve checks every k in the branch through one million.
For arbitrary larger k we give a prime p ≤ 3413 with k - 2p free of
prime divisors through 41. The 35 rows depend only on k modulo 210.
Each has ten primes and each of the nine further primes can obstruct
at most one entry. The remaining tasks are to continue the sieve to
the cube root and to improve a representation with a semiprime remainder. -/

namespace OMA.R_oeis_a002091_R1_H2_R1_H3_R1
open Finset

private theorem stripe {d k i : ℕ} (hd : 0 < d) (hi : i < k) :
    Nat.testBit ((2^(d*k)-1)/(2^d-1)) (d*i) = true := by
  let w := 2^d - 1
  let F := fun j : ℕ => (2^(d*j)-1)/w
  have ht : 1 < 2^d := Nat.one_lt_pow hd.ne' (by decide)
  have hw : 0 < w := by dsimp [w]; omega
  have ht' : 2^d = w+1 := by dsimp [w]; omega
  have step (j : ℕ) (ih : 2^(d*j) = w*F j + 1) : F (j+1) = 2^d * F j + 1 := by
    apply Nat.div_eq_of_eq_mul_right hw
    apply Nat.sub_eq_of_eq_add
    rw [Nat.mul_succ, pow_add, ih, ht']
    ring
  have eq (j : ℕ) : 2^(d*j) = w * F j + 1 := by
    induction j with
    | zero => simp [F]
    | succ j ih =>
      rw [step j ih, Nat.mul_succ, pow_add, ih, ht']
      ring
  change (F k).testBit (d*i) = true
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [step k (eq k), Nat.mul_zero, Nat.testBit_two_pow_mul_add _ ht, if_pos hd]
      decide
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [step k (eq k), Nat.testBit_two_pow_mul_add _ ht, Nat.mul_succ,
        if_neg (by omega), Nat.add_sub_cancel]
      exact ih (by omega)

private theorem bit_union (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (xs.foldr (fun t u => f t ||| u) 0).testBit i = true ↔
      ∃ t ∈ xs, (f t).testBit i = true := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h|⟨s,hs,hh⟩)
      · exact ⟨t,Or.inl rfl,h⟩
      · exact ⟨s,Or.inr hs,hh⟩
    · rintro ⟨s,rfl|hs,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨s,hs,h⟩

private theorem seed_prime {p : ℕ} (hp : p < 10201)
    (h : (if p ≤ 100 then decide p.Prime else decide (p.Coprime (Nat.factorial 100))) = true) :
    p.Prime := by
  split at h
  · exact of_decide_eq_true h
  · have hc : p.Coprime (Nat.factorial 100) := of_decide_eq_true h
    have hm := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have := Nat.pow_le_pow_left (show 101 ≤ p.minFac by omega) 2
    omega

private theorem marked {k i bad : ℕ} (lt : i < k) (hit : bad.testBit i = true)
    (survive : (((2^k-1 : ℕ) ^^^ bad).testBit i) = true) : False := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true lt, hit] at survive
  contradiction

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem finite_cover (k : ℕ) (lo : 300 < k) (hi : k ≤ 1000000) (res : k % 6 = 5) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = 2*p + q := by
  let geo := fun d j : ℕ => (2^(d*j)-1)/(2^d-1)
  let mult := fun d : ℕ => geo d (1000000/d+1) <<< (2*d)
  let bad := (List.range 999).foldr (fun t u => mult (t+2) ||| u) 0
  let good := ((2^1000001-1 : ℕ) ^^^ bad)
  let rows : List ℕ := [2, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 353, 359, 383, 389, 401, 419, 443, 467]
  let mask := fun p : ℕ => (good >>> 2) <<< (2*p+2)
  let covered := rows.foldr (fun p u => mask p ||| u) 0
  let goal := geo 6 166616 <<< 305
  have certified : goal &&& covered = goal := by decide +kernel
  have seeds : (rows.all fun p => decide (p < 10201 ∧
      (if p ≤ 100 then decide p.Prime else decide (p.Coprime (Nat.factorial 100))) = true)) =
      true := by decide +kernel
  have sound (m : ℕ) (hm : 2 ≤ m) (hu : m ≤ 1000000) (b : good.testBit m = true) :
      m.Prime := by
    by_contra hn
    let d := m.minFac
    have hd : 2 ≤ d := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
    have hl : d ≤ 1000 := by
      have h := Nat.minFac_sq_le_self (by omega : 0 < m) hn
      change d ^ 2 ≤ m at h
      by_contra! h'
      have := Nat.pow_le_pow_left (show 1001 ≤ d by omega) 2
      omega
    have hit : bad.testBit m = true := by
      apply (bit_union (List.range 999) (fun t => mult (t+2)) m).mpr
      refine ⟨d-2, List.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel hd]
      have lt : d < m := (Nat.not_prime_iff_minFac_lt hm).mp hn
      obtain ⟨i,ei⟩ := (show d ∣ m from Nat.minFac_dvd m)
      have hi' : 2 ≤ i := by
        by_contra! h
        have h' := Nat.mul_le_mul_left d (show i ≤ 1 by omega)
        omega
      have hi'' := (Nat.le_div_iff_mul_le (show 0 < d by omega)).mpr
        (show i*d ≤ 1000000 by rw [Nat.mul_comm, ← ei]; exact hu)
      have hlow : 2*d ≤ m := by rw [ei, Nat.mul_comm 2]; exact Nat.mul_le_mul_left d hi'
      change (geo d (1000000/d+1) <<< (2*d)).testBit m = true
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        show m - 2*d = d*(i-2) by rw [ei,Nat.mul_sub,Nat.mul_comm d 2]]
      exact ⟨hlow, stripe (by omega) (by omega)⟩
    exact marked (by omega : m < 1000001) hit b
  have hg : goal.testBit k = true := by
    change ((geo 6 166616 <<< 305).testBit k) = true
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      show k - 305 = 6*((k-305)/6) by omega]
    exact ⟨by omega, stripe (by decide) (by omega)⟩
  have hc := congrArg (fun v : ℕ => v.testBit k) certified
  change (goal &&& covered).testBit k = goal.testBit k at hc
  rw [Nat.testBit_and, hg, Bool.true_and] at hc
  obtain ⟨p,hp,hb⟩ := (bit_union rows mask k).mp hc
  have hs := List.all_eq_true.mp seeds p hp
  rw [decide_eq_true_eq] at hs
  change ((good >>> 2) <<< (2*p+2)).testBit k = true at hb
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at hb
  exact ⟨p, 2+(k-(2*p+2)), seed_prime hs.1 hs.2,
    sound (2+(k-(2*p+2))) (by omega) (by omega) hb.2, by omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem table (a : ℕ) (ha : a < 35) :
    ∃ u : ℕ → ℕ, (∀ j < 10, (u j).Prime ∧ u j ≤ 3413 ∧
      (6*a+5+6930-2*u j).Coprime 210) ∧
      ∀ j < 10, ∀ i < j, (2*u j-2*u i).Coprime 1448810778701 := by
  let rows : List ℕ := [
      977233695250512827478506282596503563,
      759231871727195429639962722826235909,
      953964403305710363838876766934495249,
      1107851790997676702062978868432646149,
      626789784876667973652761901084536837,
      922741674267476310185987994479038475,
      1057148468174790437219753976571932677,
      827399315628422581536389326163742725,
      694917293952211856448109444379750405,
      876028591076147003518378878448005131,
      920875402364373745783068275765219339,
      885780796159020962258460112593162245,
      1070778233027755873000166615003762693,
      1086328986903126019578746914553769989,
      827399307504383685608012656591024133,
      885619136351878889912109665678856203,
      1070800589187578970080967541607436299,
      872172886435751982326345004727996421,
      1105874263024592025331069755798392837,
      626748424061505020553925214536249349,
      981116499170578327049419029810868235,
      1105903280377033553441274939452731397,
      1105874271848824924575746292900237317,
      1027989808984158305586674871360884747,
      749466365249623760116001549741764613,
      922791607396036096110364232079470609,
      1105903280377033553441274939452731397,
      914974611295064455483130238050856965,
      1057148460746073010711930343035809797,
      1107850374524548279778131582249906181,
      879971784617596623032422240589254667,
      1057185065781950999324437125259112453,
      827399315628422581536389326163742725,
      977276953362394741886255212615741445,
      874129954968423248375050165704241157]
  let P := fun a j : ℕ => (rows[a]! >>> (12*j)) % 4096
  let check := fun p : ℕ =>
    if p ≤ 100 then decide p.Prime else decide (p.Coprime (Nat.factorial 100))
  let row := fun a : ℕ => (List.range 10).all fun j =>
    decide (check (P a j) = true ∧ P a j ≤ 3413 ∧ (6*a+5+6930-2*P a j).Coprime 210) &&
      ((List.range j).all fun i => decide ((2*P a j-2*P a i).Coprime 1448810778701))
  have cert : ((List.range 35).all row) = true := by decide +kernel
  have g := List.all_eq_true.mp cert a (List.mem_range.mpr ha)
  simp only [row, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at g
  refine ⟨P a, ?_, fun j hj => (g j hj).2⟩
  intro j hj
  obtain ⟨hp,le,hc⟩ := (g j hj).1
  exact ⟨seed_prime (by omega : P a j < 10201) hp, le, hc⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sieve41 (k : ℕ) (hk : 1000000 < k) (res : k % 6 = 5) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 3413 ∧ 41 < (k-2*p).minFac := by
  let a := k % 210 / 6
  obtain ⟨u,hu,hpair⟩ := table a (by dsimp [a]; omega)
  have wheel (j : Fin 10) : (k-2*u j.val).Coprime 210 := by
    obtain ⟨_,hb,h⟩ := hu j.val j.isLt
    have eq : (k-2*u j.val) % 210 = (6*a+5+6930-2*u j.val) % 210 := by
      have h6 := Nat.mod_mod_of_dvd k (show 6 ∣ 210 by decide)
      have ha : k % 210 = 6*a+5 := by dsimp [a]; omega
      have e : k = k%210+210*(k/210) := by omega
      have f : k-2*u j.val = 6*a+5+6930-2*u j.val + 210*(k/210-33) := by omega
      rw [f, Nat.add_mul_mod_self_left]
    change Nat.gcd _ 210 = 1 at h ⊢
    rw [Nat.gcd_comm, Nat.gcd_rec 210 (k-2*u j.val), eq]
    rwa [Nat.gcd_comm, Nat.gcd_rec 210 (6*a+5+6930-2*u j.val)] at h
  let T := (range 42).filter fun q => q.Prime ∧ ¬ q ∣ 210
  have size : T.card < 10 := by decide +kernel
  have dvd : ∀ q ∈ T, q ∣ 1448810778701 := by decide +kernel
  by_contra! fail
  have blocked (j : Fin 10) : ∃ q : ↥T, q.val ∣ k-2*u j.val := by
    obtain ⟨hp,hi,_⟩ := hu j.val j.isLt
    have h := fail (u j.val) hp hi
    have hq := Nat.minFac_prime (by omega : k-2*u j.val ≠ 1)
    have hx := Nat.minFac_dvd (k-2*u j.val)
    have hn : ¬ (k-2*u j.val).minFac ∣ 210 := fun he =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,hq,hx,he⟩) (wheel j)
    exact ⟨⟨_,mem_filter.mpr ⟨mem_range.mpr (by omega),hq,hn⟩⟩,hx⟩
  choose f hf using blocked
  have clash (i j : Fin 10) (hij : i < j) (he : f i = f j) : False := by
    have di := hf i
    rw [he] at di
    have dd := Nat.dvd_sub di (hf j)
    have bi := (hu i.val i.isLt).2.1
    have bj := (hu j.val j.isLt).2.1
    rw [show k-2*u i.val-(k-2*u j.val) = 2*u j.val-2*u i.val by omega] at dd
    have hq := (mem_filter.mp (f j).property).2.1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨(f j).val,hq,dd,dvd _ (f j).property⟩) (hpair j.val j.isLt i.val hij)
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_coe, Fintype.card_fin] using size)
  exact (lt_or_gt_of_ne hne).elim (fun h => clash i j h he) (fun h => clash j i h he.symm)

/-- Continue the sieve only as far as the cube root. Given a representation
whose remainder has least factor r, escape that factor without reintroducing
a smaller factor, or finish with a prime. -/
def H1 : Prop := ∀ k p q r : ℕ, 1000000 < k → k % 6 = 5 →
  p.Prime → k = 2*p+q → 2 ≤ q → ¬ q.Prime → q.minFac = r → 41 < r → r^3 ≤ k →
  ∃ u v : ℕ, u.Prime ∧ k = 2*u+v ∧ 2 ≤ v ∧ (v.Prime ∨ r < v.minFac)

/-- Past the cube root it suffices to improve products of exactly two
ordered primes. The old smaller factor is the new sieve threshold. -/
def H2 : Prop := ∀ k p r s : ℕ, 1000000 < k → k % 6 = 5 →
  p.Prime → r.Prime → s.Prime → r ≤ s → k < r^3 → k = 2*p+r*s →
  ∃ u v : ℕ, u.Prime ∧ k = 2*u+v ∧ 2 ≤ v ∧ (v.Prime ∨ r < v.minFac)

private theorem split_large (q k : ℕ) (hq : 2 ≤ q) (le : q ≤ k) (hn : ¬ q.Prime)
    (big : k < q.minFac^3) :
    ∃ s : ℕ, s.Prime ∧ q.minFac ≤ s ∧ q = q.minFac*s := by
  let r := q.minFac
  have hr : 2 ≤ r := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
  have lt : r < q := (Nat.not_prime_iff_minFac_lt hq).mp hn
  obtain ⟨s,he⟩ := (show r ∣ q from Nat.minFac_dvd q)
  have hs : 2 ≤ s := by
    by_contra! h
    have hh := Nat.mul_le_mul_left r (show s ≤ 1 by omega)
    omega
  have hm : r ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : s ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd s) (show s ∣ q from ⟨r,he.trans (Nat.mul_comm _ _)⟩))
  refine ⟨s, ?_, hm.trans (Nat.minFac_le (by omega)), he⟩
  by_contra hc
  have small : r^2 ≤ s := (Nat.pow_le_pow_left hm 2).trans
    (Nat.minFac_sq_le_self (by omega : 0 < s) hc)
  have hle : r^3 ≤ k := calc
    r^3 = r*r^2 := by ring
    _ ≤ r*s := Nat.mul_le_mul_left _ small
    _ = q := he.symm
    _ ≤ k := le
  exact Nat.not_le_of_gt big hle

theorem necessary (h : OMA.R_oeis_a002091_R1_H2_R1.H3) : H1 ∧ H2 := by
  have finish (k r : ℕ) (hk : 1000000 < k) (res : k % 6 = 5) :
      ∃ u v : ℕ, u.Prime ∧ k = 2*u+v ∧ 2 ≤ v ∧ (v.Prime ∨ r < v.minFac) := by
    obtain ⟨p,q,hp,hq,eq⟩ := h k (by omega) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
    exact ⟨p,q,hp,eq,hq.two_le,Or.inl hq⟩
  constructor
  · intro k p q r hk res _ _ _ _ _ _ _
    exact finish k r hk res
  · intro k p r s hk res _ _ _ _ _ _
    exact finish k r hk res

theorem main : H1 → H2 → OMA.R_oeis_a002091_R1_H2_R1.H3 := by
  intro h1 h2 k hmod lo odd _
  have res : k % 6 = 5 := by have := Nat.odd_iff.mp odd; omega
  by_cases hi : k ≤ 1000000
  · exact finite_cover k lo hi res
  have hk : 1000000 < k := by omega
  have climb (b : ℕ) :
      ∃ p q : ℕ, p.Prime ∧ k = 2*p+q ∧ 2 ≤ q ∧ (q.Prime ∨ 41+b < q.minFac) := by
    induction b with
    | zero =>
      obtain ⟨p,hp,bound,clean⟩ := sieve41 k hk res
      exact ⟨p,k-2*p,hp,by omega,by omega,Or.inr clean⟩
    | succ b ih =>
      obtain ⟨p,q,hp,eq,hq,good⟩ := ih
      by_cases prime : q.Prime
      · exact ⟨p,q,hp,eq,hq,Or.inl prime⟩
      have cur := good.resolve_left prime
      by_cases more : 41+b.succ < q.minFac
      · exact ⟨p,q,hp,eq,hq,Or.inr more⟩
      rw [show 41+b.succ = q.minFac by omega]
      rcases le_or_gt (q.minFac^3) k with small|large
      · exact h1 k p q q.minFac hk res hp eq hq prime rfl (by omega) small
      · obtain ⟨s,hs,le,fac⟩ := split_large q k hq (by omega) prime large
        exact h2 k p q.minFac s hk res hp (Nat.minFac_prime (by omega)) hs le large
          (eq.trans (congrArg (fun t => 2*p+t) fac))
  obtain ⟨p,q,hp,eq,hq,good⟩ := climb k
  have := Nat.minFac_le (by omega : 0 < q)
  exact ⟨p,q,hp,good.resolve_right (by omega),eq⟩

end OMA.R_oeis_a002091_R1_H2_R1_H3_R1
