import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2
import Mathlib

/-!
The finite seed census uses the propagation and collision lemmas from PR #82610.
The general path argument was also documented by the parent authors in their
two-repeated-prime research notes. These proofs validate the arithmetic paths
and the partial Pocklington certificates supplied in the handoff.
-/

namespace OMASeedPaths

open OMAWitegTwoSmall

abbrev Model (n w z : ℕ) :=
  Erdos1052.IsUnitaryPerfect n ∧
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = w ∨ q = z) ∧
    2100 ≤ w ∧ w ≤ 24989 ∧ 54525953 ≤ z ∧
    (∀ q ∈ ([3,5,7,19,31,223,607] : List ℕ), q ∣ n) ∧
    (∀ q, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)

def ordinary (w q : ℕ) : Bool :=
  decide (q ≠ w ∧ (q < 54525953 ∨ q % 3 ≠ 2 ∨ (q - 1) % 2^21 ≠ 0))

theorem ordinary_ne {n w z q : ℕ} (model : Model n w z) (residue : z % 3 = 2)
    (period : 2^21 ∣ z - 1) (ok : ordinary w q = true) : q ≠ w ∧ q ≠ z := by
  obtain ⟨different, reason⟩ := of_decide_eq_true ok
  refine ⟨different, ?_⟩
  rintro rfl
  rcases reason with low | bad | bad
  · exact (not_lt_of_ge model.2.2.2.2.1) low
  · exact bad residue
  · exact bad (Nat.mod_eq_zero_of_dvd period)

theorem fermat_period {n w z t : ℕ} (model : Model n w z)
    (big : 20 ≤ t) (divides : z ∣ Nat.fermatNumber t) : 2^21 ∣ z - 1 := by
  have prime := ((model.2.1 z).mpr (Or.inr rfl)).1
  obtain ⟨v, hv⟩ := Nat.fermat_primeFactors_one_lt t z (by omega) prime divides
  have dividesPower : 2^21 ∣ 2^(t + 2) := pow_dvd_pow 2 (by omega)
  have eqn : z - 1 = v * 2^(t + 2) := by omega
  rw [eqn]
  exact dividesPower.trans (dvd_mul_left _ _)

def follows (prime : ℕ → Bool) (w divisor : ℕ) : ℕ → List ℕ → Bool
  | value, [] => decide (value % divisor = 0)
  | value, q :: rest =>
    prime q && decide (2100 ≤ q) && ordinary w q && decide (value % q = 0) &&
      follows prime w divisor (q + 1) rest

theorem follows_sound {n w z : ℕ} (model : Model n w z) (residue : z % 3 = 2)
    (period : 2^21 ∣ z - 1) {prime : ℕ → Bool} (sound : ∀ p, prime p = true → p.Prime)
    {divisor : ℕ} (path : List ℕ) {p value : ℕ} (mem : p ∈ n.primeFactors) (large : 2100 ≤ p)
    (dv : value ∣ 1 + p^n.factorization p) (ok : follows prime w divisor value path = true) :
    ∃ donor, donor ∈ n.primeFactors ∧ 2100 ≤ donor ∧
      divisor ∣ 1 + donor^n.factorization donor := by
  induction path generalizing p value with
  | nil =>
    exact ⟨p, mem, large, (Nat.dvd_of_mod_eq_zero (of_decide_eq_true ok)).trans dv⟩
  | cons q rest ih =>
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨qmarked, qlarge⟩, qordinary⟩, qdiv⟩, tail⟩ := ok
    have qp := sound q qmarked
    have ⟨qw, qz⟩ := ordinary_ne model residue period qordinary
    have memq := odd_enters model qp (by omega)
      (((Nat.dvd_of_mod_eq_zero qdiv).trans dv).trans (component_dvd model mem))
    have eqn := successor model qp (by omega) qw qz memq
    exact ih memq qlarge (by rw [eqn]) tail

theorem seed {n w z j : ℕ} (model : Model n w z)
    (hit : ∃ k, n.factorization w = j * (2*k + 1)) :
    w ∈ n.primeFactors ∧ w^j + 1 ∣ 1 + w^n.factorization w := by
  obtain ⟨k, exponent⟩ := hit
  have ⟨wp, _, sq⟩ := (model.2.1 w).mpr (Or.inl rfl)
  have wm := support model wp ((dvd_pow_self w (by decide : 2 ≠ 0)).trans sq)
  have odd : Odd (2*k + 1) := ⟨k, rfl⟩
  exact ⟨wm, by simpa only [exponent, pow_mul, one_pow, Nat.add_comm] using
    odd.nat_add_dvd_pow_add_pow (x := w^j) (y := 1)⟩

def check (prime : ℕ → Bool) (w j : ℕ) (record : List ℕ × ℕ × ℕ) : Bool :=
  let (path, q, tag) := record
  match tag with
  | 0 => prime q && decide (2 < q ∧ q < 2100 ∧ q ∉ ([3,5,7,19,31,223,607] : List ℕ)) &&
      follows prime w q (w^j + 1) path
  | 1 => decide (q ∈ ([3,5,7,19] : List ℕ)) && follows prime w q (w^j + 1) path
  | 2 => prime q && decide (2 < q) && ordinary w q && follows prime w (q^2) (w^j + 1) path
  | _ => false

theorem check_sound {n w z t j : ℕ} (model : Model n w z)
    (big : 20 ≤ t) (divides : z ∣ Nat.fermatNumber t) (residue : z % 3 = 2)
    (hit : ∃ k, n.factorization w = j*(2*k+1))
    {prime : ℕ → Bool} (sound : ∀ p, prime p = true → p.Prime)
    {record : List ℕ × ℕ × ℕ} (ok : check prime w j record = true) : False := by
  obtain ⟨wm, wd⟩ := seed model hit
  have period := fermat_period model big divides
  have follow {q : ℕ} {path : List ℕ} (h : follows prime w q (w^j+1) path = true) :=
    follows_sound model residue period sound path wm model.2.2.1 wd h
  obtain ⟨path, q, tag⟩ := record
  cases tag with
  | zero =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨qp, lo, hi, outside⟩, pathOK⟩ := ok
    obtain ⟨donor, mem, _, dvd⟩ := follow pathOK
    have qm := odd_enters model (sound q qp) (by omega) (dvd.trans (component_dvd model mem))
    have options := model.2.2.2.2.2.2 q (sound q qp) (Nat.dvd_of_mem_primeFactors qm) hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at outside
    rcases options with h | h
    · omega
    · exact outside h
  | succ tag =>
    cases tag with
    | zero =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨donor, mem, large, dvd⟩ := follow ok.2
      exact saturated model large mem ok.1 dvd
    | succ tag =>
      cases tag with
      | zero =>
        simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨⟨qp, lo⟩, ordinaryQ⟩, pathOK⟩ := ok
        obtain ⟨donor, mem, _, dvd⟩ := follow pathOK
        obtain ⟨qw, qz⟩ := ordinary_ne model residue period ordinaryQ
        exact no_square model (sound q qp) (by omega) qw qz (dvd.trans (component_dvd model mem))
      | succ tag => simp [check] at ok

end OMASeedPaths

namespace Pocklington

/-- Repeated squaring with structural fuel. -/
def modular (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | fuel + 1, a, k =>
    let b := modular p fuel (a * a % p) (k / 2)
    if k % 2 = 1 then a * b % p else b

theorem modular_eq (p fuel a k : ℕ) (hk : k < 2 ^ fuel) :
    modular p fuel a k = a ^ k % p := by
  induction fuel generalizing a k with
  | zero =>
    have hzero : k = 0 := by simpa using hk
    subst k
    simp [modular]
  | succ f ih =>
    rw [pow_succ] at hk
    simp only [modular, ih _ _ (by omega : k / 2 < 2 ^ f)]
    have hsquare : ((a * a % p) ^ (k / 2)) % p = (a ^ (2 * (k / 2))) % p := by
      rw [← Nat.pow_mod, ← pow_two, ← pow_mul]
    rw [hsquare]
    split
    next hodd =>
      conv_rhs => rw [show k = 2 * (k / 2) + 1 by omega, pow_succ]
      rw [Nat.mul_mod a, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm a]
    next heven =>
      rw [show 2 * (k / 2) = k by omega]

def power (p k a : ℕ) : ℕ := modular p (k.log2 + 1) a k

theorem power_eq (p k a : ℕ) : power p k a = a ^ k % p :=
  modular_eq _ _ _ _ Nat.lt_log2_self

private theorem power_mod {n r : ℕ} (hr : 1 < r) (hrn : r ∣ n) (a k : ℕ) :
    ((a : ZMod r) ^ k = 1) ↔ power n k a % r = 1 := by
  let : NeZero r := ⟨by omega⟩
  rw [power_eq, Nat.mod_mod_of_dvd _ hrn, ← Nat.cast_pow]
  constructor
  · intro h
    simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr] using
      congrArg ZMod.val h
  · intro h
    apply ZMod.val_injective r
    simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr] using h

private theorem order_factor {A d q e : ℕ} (Apos : 0 < A) (qp : q.Prime)
    (qd : q ^ e ∣ A) (dd : d ∣ A) (not_div : ¬d ∣ A / q) : q ^ e ∣ d := by
  by_cases epos : e = 0
  · simp [epos]
  have qA : q ∣ A := (dvd_pow_self q epos).trans qd
  have nd : ¬q ∣ A / d := by
    intro h
    apply not_div
    apply (Nat.dvd_div_iff_mul_dvd qA).mpr
    simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd dd).mp h
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos dd Apos
  have division : d * (A / d) = A := Nat.mul_div_cancel' dd
  have second_pos : 0 < A / d := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at division
    omega
  have eqn : A.factorization q = d.factorization q := by
    conv_lhs => rw [← division]
    rw [Nat.factorization_mul dpos.ne' second_pos.ne']
    simp [Nat.factorization_eq_zero_of_not_dvd nd]
  apply (qp.pow_dvd_iff_le_factorization dpos.ne').mpr
  exact eqn ▸ (qp.pow_dvd_iff_le_factorization Apos.ne').mp qd

private theorem product_dvd {m : ℕ} (rows : List (ℕ × ℕ × ℕ))
    (pr : ∀ row ∈ rows, row.1.Prime) (hd : (rows.map Prod.fst).Nodup)
    (hr : ∀ row ∈ rows, row.1 ^ row.2.1 ∣ m) :
    (rows.map fun row => row.1 ^ row.2.1).prod ∣ m := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hn := List.nodup_cons.mp hd
    have hc : Nat.Coprime (r.1 ^ r.2.1) (rs.map fun row => row.1 ^ row.2.1).prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro a ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      apply Nat.coprime_pow_primes _ _ (pr r (by simp)) (pr s (by simp [hs]))
      intro h
      exact hn.1 (h ▸ List.mem_map.mpr ⟨s, hs, rfl⟩)
    exact hc.mul_dvd_of_dvd_of_dvd (hr r (by simp))
      (ih (fun s hs => pr s (by simp [hs])) hn.2 (fun s hs => hr s (by simp [hs])))

/-- Partial Pocklington criterion using certified prime factors of a divisor of `n - 1`. -/
theorem check {n : ℕ} (hn : 1 < n) (rows : List (ℕ × ℕ × ℕ))
    (pr : ∀ row ∈ rows, row.1.Prime) (hd : (rows.map Prod.fst).Nodup)
    (Fdiv : (rows.map fun row => row.1 ^ row.2.1).prod ∣ n - 1)
    (size : n < (rows.map fun row => row.1 ^ row.2.1).prod ^ 2)
    (congs : ∀ row ∈ rows, power n (n - 1) row.2.2 = 1 ∧
      Nat.Coprime (power n ((n - 1) / row.1) row.2.2 - 1) n) :
    n.Prime := by
  by_contra hcomposite
  let r := n.minFac
  have rp : r.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have rdiv : r ∣ n := Nat.minFac_dvd n
  let : Fact r.Prime := ⟨rp⟩
  have all : ∀ row ∈ rows, row.1 ^ row.2.1 ∣ r - 1 := by
    intro row hm
    have hrow := congs row hm
    have hhit : (row.2.2 : ZMod r) ^ (n - 1) = 1 :=
      (power_mod rp.one_lt rdiv _ _).mpr (by rw [hrow.1, Nat.mod_eq_of_lt rp.one_lt])
    have hnonzero : (row.2.2 : ZMod r) ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by omega : n - 1 ≠ 0)] at hhit
      exact zero_ne_one hhit
    have hnd : ¬orderOf (row.2.2 : ZMod r) ∣ (n - 1) / row.1 := by
      intro h
      have hmod := (power_mod rp.one_lt rdiv _ _).mp (orderOf_dvd_iff_pow_eq_one.mp h)
      have hmodeq : Nat.ModEq r 1 (power n ((n - 1) / row.1) row.2.2) := by
        change 1 % r = _
        rw [hmod, Nat.mod_eq_of_lt rp.one_lt]
      have hgcd := Nat.dvd_gcd hmodeq.dvd' rdiv
      rw [show Nat.gcd _ _ = 1 from hrow.2] at hgcd
      exact rp.not_dvd_one hgcd
    have qd : row.1 ^ row.2.1 ∣ (rows.map fun s => s.1 ^ s.2.1).prod :=
      List.dvd_prod (List.mem_map.mpr ⟨row, hm, rfl⟩)
    exact (order_factor (by omega) (pr row hm) (qd.trans Fdiv)
      (orderOf_dvd_iff_pow_eq_one.mpr hhit) hnd).trans
      (ZMod.orderOf_dvd_card_sub_one hnonzero)
  have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt rp.one_lt) (product_dvd rows pr hd all)
  have hs : (rows.map fun row => row.1 ^ row.2.1).prod ^ 2 ≤ r ^ 2 := by
    gcongr
    omega
  exact (not_le_of_gt size) (hs.trans (Nat.minFac_sq_le_self (by omega) hcomposite))

end Pocklington

namespace OMASeedPrimes

structure Entry where
  p : ℕ
  rows : List (ℕ × ℕ × ℕ)

inductive Table where
  | empty
  | node (entry : Entry) (left right : Table)

def Table.lookup : Table → ℕ → Option Entry
  | .empty, _ => none
  | .node entry left right, p =>
    if p = entry.p then some entry
    else if p < entry.p then left.lookup p
    else right.lookup p

def marked (table : Table) (p : ℕ) : Bool :=
  if p < 1024 then decide p.Prime else (table.lookup p).isSome

def factor (entry : Entry) : ℕ :=
  (entry.rows.map (fun row => row.1 ^ row.2.1)).prod

def validEntry (prime : ℕ → Bool) (entry : Entry) : Bool :=
  decide (1 < entry.p ∧ (entry.rows.map Prod.fst).Nodup ∧
    factor entry ∣ entry.p - 1 ∧ entry.p < (factor entry)^2) &&
  entry.rows.all (fun row =>
    decide (row.1 < entry.p) && prime row.1 &&
    decide (Pocklington.power entry.p (entry.p - 1) row.2.2 = 1 ∧
      Nat.Coprime (Pocklington.power entry.p ((entry.p - 1) / row.1) row.2.2 - 1) entry.p))

def Table.valid (prime : ℕ → Bool) : Table → Bool
  | .empty => true
  | .node entry left right => validEntry prime entry && left.valid prime && right.valid prime

theorem Table.lookup_valid {prime : ℕ → Bool} {table : Table} {p : ℕ} {entry : Entry}
    (ok : table.valid prime = true) (found : table.lookup p = some entry) :
    entry.p = p ∧ validEntry prime entry = true := by
  induction table with
  | empty => simp [Table.lookup] at found
  | node root left right leftIH rightIH =>
    simp only [Table.valid, Bool.and_eq_true] at ok
    by_cases same : p = root.p
    · have eqn : root = entry := by simpa [Table.lookup, same] using found
      subst entry
      exact ⟨same.symm, ok.1.1⟩
    · by_cases lower : p < root.p
      · exact leftIH ok.1.2 (by simpa [Table.lookup, same, lower] using found)
      · exact rightIH ok.2 (by simpa [Table.lookup, same, lower] using found)

theorem marked_sound {table : Table} (checked : table.valid (marked table) = true) :
    ∀ p, marked table p = true → p.Prime := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro accepted
    unfold marked at accepted
    split at accepted
    · exact of_decide_eq_true accepted
    · cases lookup : table.lookup p with
      | none => simp [lookup] at accepted
      | some entry =>
        obtain ⟨same, ok⟩ := Table.lookup_valid checked lookup
        simp only [validEntry, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
        obtain ⟨⟨large, unique, divides, size⟩, rowsOK⟩ := ok
        rw [← same]
        refine Pocklington.check large entry.rows ?_ unique divides size ?_
        · intro row mem
          obtain ⟨⟨lower, qMarked⟩, _⟩ := rowsOK row mem
          exact ih row.1 (lower.trans_eq same) qMarked
        · intro row mem
          exact (rowsOK row mem).2

theorem valid_node {prime : ℕ → Bool} {entry : Entry} {left right : Table}
    (atRoot : validEntry prime entry = true) (atLeft : left.valid prime = true)
    (atRight : right.valid prime = true) : (Table.node entry left right).valid prime = true := by
  simp [Table.valid, atRoot, atLeft, atRight]

end OMASeedPrimes
namespace OMASeedPrimes

def primes126 : Table :=
  (.node ⟨11588694500699387069571107806901281, [(2483561, 1, 2), (592049, 1, 2), (51769, 1, 2), (15601, 1, 2)]⟩
  (.node ⟨4597048404028675666578013352598481, [(2820172147445273, 1, 2), (2381957, 1, 2)]⟩
  (.node ⟨3300402961140159332075886478843921, [(2389568941285433, 1, 2), (1033, 1, 2)]⟩
  (.node ⟨2532198229885568618928934744949521, [(4077163033, 1, 2), (120709, 1, 2), (8167, 1, 2)]⟩
  (.node ⟨2103853051156309359293030678230561, [(32433416803940881, 1, 2), (576221, 1, 2)]⟩
  (.node ⟨2018912805161372436132570014323441, [(31771943638699321, 1, 2), (475621, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2183173971466767080261868450837121, [(1629070238281, 1, 2), (352133, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3238363482558893911783619391169201, [(1279290401, 1, 2), (31454201, 1, 2), (25673, 1, 2)]⟩
  (.node ⟨3189469030746899785725587414030641, [(115189835041, 1, 2), (335641, 1, 2), (20393, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨4168385204176805880672413478397921, [(2685468135646433, 1, 2), (1041961, 1, 2)]⟩
  (.node ⟨3694952483152949230418967394927441, [(1387554580073, 1, 2), (1724689, 1, 2)]⟩
  (.node ⟨3542412858896316875815811900745121, [(52021883047529, 1, 2), (2129, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3810437977521229944823528133174641, [(8857593881, 1, 2), (1355329, 1, 2), (4297, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4559564182910476656614854723583281, [(76757033, 1, 2), (457057, 1, 2), (26113, 1, 2)]⟩
  (.node ⟨4197861080366587117288070888670121, [(35997473, 1, 2), (14353441, 1, 2), (10424857, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨6910906493626446642295891413180721, [(2857435793, 1, 2), (20571977, 1, 2), (1543, 1, 2)]⟩
  (.node ⟨6016587045809777841364060733287201, [(103700777, 1, 2), (426193, 1, 2), (417133, 1, 2)]⟩
  (.node ⟨5478225203124195986988160138641361, [(698481658489, 1, 2), (2488709, 1, 2)]⟩
  (.node ⟨5453907296883606282739156227308641, [(371221241, 1, 2), (8274793, 1, 2), (6709, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨5995461178645202469185539761140161, [(54751535040787681, 1, 2), (13093, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨6606423792494446664732299885276561, [(11715412409, 1, 2), (2607989, 1, 2), (288577, 1, 2)]⟩
  (.node ⟨6080355973425635249875707733074241, [(55137809048898721, 1, 2), (3037, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨9758071857229250117751546549473521, [(69850096124591161, 1, 2), (2198617, 1, 2)]⟩
  (.node ⟨8395722160733174234576141777340241, [(35997473, 1, 2), (14353441, 1, 2), (10424857, 1, 2)]⟩
  (.node ⟨7634750989372219596678227578050001, [(175762501, 1, 2), (115993169, 1, 2), (78137, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨9092388858555543877698533020552561, [(336769, 1, 2), (132049, 1, 2), (53, 2, 2), (1721, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨10929834263592060030935163642132961, [(4348533989850593, 1, 2), (6869, 1, 2)]⟩
  (.node ⟨10903108242857668215546819852424081, [(609059569, 1, 2), (38427761, 1, 2), (7131017, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨30348382721190175279347846206832481, [(64124709910321, 1, 2), (1065137, 1, 2)]⟩
  (.node ⟨14550319896055417478195624361929041, [(988609049, 1, 2), (52321, 1, 2), (23561, 1, 2)]⟩
  (.node ⟨12692874307302579241522209428149681, [(81539947625033, 1, 2), (690589, 1, 2)]⟩
  (.node ⟨12252450128450161087294556274930961, [(278541656474801, 1, 2), (1092961, 1, 2)]⟩
  (.node ⟨12242597922617757056309567258907841, [(6536780898209, 1, 2), (197786161, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨12541198648278338411217715344205201, [(48021295268249, 1, 2), (23081, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨13734813172399142749845052893215041, [(1693265081, 1, 2), (40711133, 1, 2), (2878873, 1, 2)]⟩
  (.node ⟨12856428535339625685346300680859441, [(1698591833, 1, 2), (102101, 1, 2), (5003, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨18646506590231122396455571726554961, [(167640365953, 1, 2), (101489, 1, 2), (1993, 1, 2)]⟩
  (.node ⟨17443707603208419326451646553112241, [(10163942329, 1, 2), (16657, 1, 2), (12973, 1, 2)]⟩
  (.node ⟨15252008317242621506466957628230001, [(781988444737, 1, 2), (334333, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨17564902430128386638681711360700001, [(233702576509601, 1, 2), (5, 5, 2)]⟩
  .empty
  .empty))
  (.node ⟨28939381801666533925631273464720081, [(47030393, 1, 2), (10977289, 1, 2), (221941, 1, 2)]⟩
  (.node ⟨27567911952293971340052172061361361, [(6906181969687193, 1, 2), (37361, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨50461722210467318621022835192593361, [(1357561, 1, 2), (118361, 1, 2), (101513, 1, 2), (67801, 1, 2)]⟩
  (.node ⟨44290082600982554235217716430683601, [(87691279111433, 1, 2), (376241, 1, 2)]⟩
  (.node ⟨40524291923042483760433712022447601, [(79522749457, 1, 2), (1789993, 1, 2), (12289, 1, 2)]⟩
  (.node ⟨38305657481146662559107150940769761, [(467039950961, 1, 2), (3823, 1, 2), (2357, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨41920319524257698389614578002489681, [(80798563873, 1, 2), (105401, 1, 2), (100957, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨45861258307015134724157737009300561, [(1701445250099729, 1, 2), (100829, 1, 2)]⟩
  (.node ⟨44502905660796159332227777267324081, [(16631643295889, 1, 2), (8969, 1, 2), (5843, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨62387431097735862232691464697668081, [(176617427081440441, 1, 2), (27361, 1, 2)]⟩
  (.node ⟨59814601994953135972367408139222001, [(90024609447481, 1, 2), (5548217, 1, 2)]⟩
  (.node ⟨53533252760529959822828802727877521, [(9848845561, 1, 2), (23833, 1, 2), (11959, 1, 2)]⟩
  .empty
  .empty)
  .empty)
  (.node ⟨72031788960748531493555039108456881, [(2380648033, 1, 2), (79717177, 1, 2), (8325433, 1, 2)]⟩
  (.node ⟨68355535387039683488878252142831761, [(18847211850809, 1, 2), (1757417, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes125 : Table :=
  (.node ⟨25240032132945113518830025546321, [(11412353, 1, 2), (185177, 1, 2), (14389, 1, 2)]⟩
  (.node ⟨3559189923408426206083558415761, [(70232849, 1, 2), (18994169, 1, 2), (3593, 1, 2)]⟩
  (.node ⟨2235218376926261154591200640721, [(91011593, 1, 2), (1768537, 1, 2), (40193, 1, 2)]⟩
  (.node ⟨1541043366884821594202274990241, [(782921, 1, 2), (246469, 1, 2), (198193, 1, 2)]⟩
  (.node ⟨889182196085208919731462706801, [(620569, 1, 2), (49033, 1, 2), (2069, 1, 2), (1511, 1, 2)]⟩
  (.node ⟨684893390706596023428802341601, [(17105401, 1, 2), (8949113, 1, 2), (1594897, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1040656368167377264876866268561, [(827821249, 1, 2), (51257, 1, 2), (3121, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1979983413049786468835878190881, [(58528427615873, 1, 2), (34157, 1, 2)]⟩
  (.node ⟨1965798517192006174318617867841, [(58318397584913, 1, 2), (4452893, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2852886023452302892838624391361, [(6188279258017, 1, 2), (12721, 1, 2)]⟩
  (.node ⟨2601939223869084143320574039041, [(780228041, 1, 2), (5869, 1, 2), (2, 10, 7)]⟩
  (.node ⟨2261725257959372214454866526561, [(38877645977, 1, 2), (16273, 1, 2), (1609, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2620065869331929312477540513521, [(34708433, 1, 2), (1939801, 1, 2), (4561, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3328312336388997401006408593441, [(1290021770434321, 1, 2), (4093, 1, 2)]⟩
  (.node ⟨3305962252561564539639868534081, [(31604019961, 1, 2), (23197, 1, 2), (2393, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨13637354616820151344384011534001, [(11701577, 1, 2), (28201, 1, 2), (22073, 1, 2)]⟩
  (.node ⟨5982461418606007367329357759921, [(91336969, 1, 2), (65521, 1, 2), (1321, 1, 2)]⟩
  (.node ⟨4072243130959906082805380678161, [(1426927316116681, 1, 2), (437881, 1, 2)]⟩
  (.node ⟨3787196907387793838002734260401, [(1236857, 1, 2), (11789, 1, 2), (10369, 1, 2), (2617, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨4347488646554996077315997673121, [(7652273, 1, 2), (733813, 1, 2), (17681, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨11580115765335601664901052325281, [(33419729041, 1, 2), (34686121, 1, 2)]⟩
  (.node ⟨7425724083402419885796284074081, [(113345813776673, 1, 2), (319993, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨16977302620692158288294012895361, [(100265513, 1, 2), (29058137, 1, 2), (7633517, 1, 2)]⟩
  (.node ⟨15340813444889206185326671111441, [(983329, 1, 2), (72889, 1, 2), (15473, 1, 2), (2273, 1, 2)]⟩
  (.node ⟨14698506883512087408187094599921, [(70346696753, 1, 2), (2677, 1, 2), (809, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨16699498366563032220231304758721, [(36688123001, 1, 2), (38010481, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨20420142261830913650922659318161, [(220778013697, 1, 2), (39970741, 1, 2)]⟩
  (.node ⟨17133378791288305586675851583281, [(143334449, 1, 2), (51349, 1, 2), (29297, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨295552677479218841211757669515361, [(715078186108193, 1, 2), (537673, 1, 2)]⟩
  (.node ⟨116814255708444585590143001133121, [(7642455616764961, 1, 2), (13577, 1, 2)]⟩
  (.node ⟨71815767619073453890297691640961, [(178371481, 1, 2), (10947437, 1, 2), (5231, 1, 2)]⟩
  (.node ⟨43132073071666513821381770500321, [(20998696337, 1, 2), (39989, 1, 2), (13009, 1, 2)]⟩
  (.node ⟨37382413617586929575324452407601, [(400154129, 1, 2), (109397, 1, 2), (38449, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨61733158903974217707034582596721, [(3743737, 1, 2), (1414697, 1, 2), (9437, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨79033204403126966459307318569041, [(1315935358273, 1, 2), (56063461, 1, 2)]⟩
  (.node ⟨74737490071732982013589215433561, [(2879713, 1, 2), (1288993, 1, 2), (453421, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨149892617121181849949731644492481, [(1240272601, 1, 2), (95617, 1, 2), (239, 1, 2)]⟩
  (.node ⟨146990473147828802628382415178001, [(504290369799353, 1, 2), (18061, 1, 2)]⟩
  (.node ⟨130402542887696297468147903732641, [(1818521, 1, 2), (54541, 1, 2), (2081, 1, 2), (1879, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨149474980143465964027178430867121, [(2879713, 1, 2), (1288993, 1, 2), (453421, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨232650659581349122471194596889121, [(73435081, 1, 2), (51123833, 1, 2), (12409801, 1, 2)]⟩
  (.node ⟨163131072425640003473315666647201, [(5193086377, 1, 2), (2687953, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨709297357905292617854243306230321, [(1107771663593033, 1, 2), (182057, 1, 2)]⟩
  (.node ⟨449524223716895131919220223457761, [(1083116009, 1, 2), (232117, 1, 2), (142697, 1, 2)]⟩
  (.node ⟨393289817104883233863848614214161, [(14023013533204681, 1, 2), (4925573, 1, 2)]⟩
  (.node ⟨297451499708321153704719578153281, [(15617501, 1, 2), (159737, 1, 2), (78721, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨408618951162712493385112927727281, [(4827737, 1, 2), (381097, 1, 2), (107693, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨559183552204844930587099513130641, [(983588121141113, 1, 2), (18287153, 1, 2)]⟩
  (.node ⟨525065353836587316202639679711521, [(69540172301417, 1, 2), (6709, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1491242007241786976953098053964961, [(3451793, 1, 2), (9337, 1, 2), (7643, 1, 2), (1489, 1, 2)]⟩
  (.node ⟨815914627688295862931172329543041, [(20197953209277121, 1, 2), (13249, 1, 2)]⟩
  (.node ⟨807663875173602276400185015533761, [(100238641, 1, 2), (137209, 1, 2), (45121, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨887589368131007559012227028519841, [(21066435010829521, 1, 2), (1207429, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1760051790393357774251646176925601, [(24920369, 1, 2), (4871569, 1, 2), (47057, 1, 2)]⟩
  (.node ⟨1582564324343001868063282712301601, [(111237056321, 1, 2), (1222633, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes124 : Table := .node ⟨1876991671686065746557582998604721, [(1802051729402633, 1, 2), (26417, 1, 2)]⟩ primes125 primes126

def primes123 : Table :=
  (.node ⟨188010902849828281, [(61320617, 1, 2), (4127, 1, 2)]⟩
  (.node ⟨161264610129033361, [(283958281, 1, 2), (2383, 1, 2)]⟩
  (.node ⟨154918283072931601, [(114769, 1, 2), (983, 1, 2), (251, 1, 2)]⟩
  (.node ⟨150706956858160561, [(21115837, 1, 2), (101, 1, 2)]⟩
  (.node ⟨138973885099482721, [(263603761, 1, 2), (89, 1, 2)]⟩
  (.node ⟨134808915106711081, [(11393, 1, 2), (6997, 1, 2), (211, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨146582080920071161, [(14897, 1, 2), (1069, 1, 2), (277, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨154236517796686561, [(55540349, 1, 2), (11783, 1, 2)]⟩
  (.node ⟨151119023317476241, [(14633, 1, 2), (977, 1, 2), (617, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨160454101043367601, [(33893, 1, 2), (3967, 1, 2), (137, 1, 2)]⟩
  (.node ⟨155813229624823321, [(289241, 1, 2), (11813, 1, 2)]⟩
  (.node ⟨155181101375194441, [(11801, 1, 2), (11489, 1, 2), (373, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨158254294699451761, [(16546793, 1, 2), (593, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨161156365229456521, [(1071181, 1, 2), (19, 2, 2), (53, 1, 2)]⟩
  (.node ⟨160777937161671481, [(10657, 1, 2), (5953, 1, 2), (313, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨170949184172209561, [(24337, 1, 2), (293, 1, 2), (113, 1, 2)]⟩
  (.node ⟨167246906578034401, [(1489, 1, 2), (1237, 1, 2), (167, 1, 2), (157, 1, 2)]⟩
  (.node ⟨165253009528123921, [(2269, 1, 2), (1949, 1, 2), (631, 1, 2)]⟩
  (.node ⟨164702327257373401, [(675221, 1, 2), (11, 3, 2)]⟩
  .empty
  .empty)
  (.node ⟨165915649728048001, [(288024001, 1, 2), (1091, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨169708332433081681, [(76961, 1, 2), (757, 1, 2), (431, 1, 2)]⟩
  (.node ⟨169595863675026361, [(4480013, 1, 2), (2011, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨177430227310659601, [(11914033, 1, 2), (12203, 1, 2)]⟩
  (.node ⟨175403466773102881, [(15121, 1, 2), (3917, 1, 2), (283, 1, 2)]⟩
  (.node ⟨174827595081643561, [(59131649, 1, 2), (6079, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨176617427081440441, [(27361, 1, 2), (10861, 1, 2), (239, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨182900984637645601, [(43669, 1, 2), (4099, 1, 2), (277, 1, 2)]⟩
  (.node ⟨177604763138747881, [(59599457, 1, 2), (359, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨7152264447113294599592190001, [(863561, 1, 2), (1361, 1, 2), (827, 1, 2), (673, 1, 2)]⟩
  (.node ⟨685998553976585716062039121, [(23277833, 1, 2), (608609, 1, 2), (2753, 1, 2)]⟩
  (.node ⟨194594741266789921, [(3669709, 1, 2), (223, 1, 2)]⟩
  (.node ⟨192731638309379161, [(62085689, 1, 2), (6229, 1, 2)]⟩
  (.node ⟨190697711723992201, [(23752777, 1, 2), (109, 1, 3)]⟩
  .empty
  .empty)
  (.node ⟨192917344065926521, [(2141917, 1, 2), (733, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨387487739811113113201622881, [(792619481, 1, 2), (2053, 1, 2), (1033, 1, 2)]⟩
  (.node ⟨194968976808457321, [(102001, 1, 2), (6247, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1872879065707627614582548881, [(4697081, 1, 2), (19081, 1, 2), (1399, 1, 2)]⟩
  (.node ⟨1021857033354122706443395201, [(109048721, 1, 2), (4637, 1, 2), (1297, 1, 2)]⟩
  (.node ⟨770294507532723563809373281, [(19625168885041, 1, 2), (313, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1461337755163843928470427401, [(165796129, 1, 2), (174877, 1, 2), (2377, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨6238867471966995629304138001, [(575792691433, 1, 2), (2269, 1, 2)]⟩
  (.node ⟨2922675510327687856940854801, [(165796129, 1, 2), (174877, 1, 2), (2377, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨106872697560629412749637134161, [(314476297, 1, 2), (735073, 1, 2), (126481, 1, 2)]⟩
  (.node ⟨19923395452541062976973661801, [(582704497, 1, 2), (8400901, 1, 2)]⟩
  (.node ⟨11545603532287048008639073441, [(577817, 1, 2), (19289, 1, 2), (2593, 1, 2), (2377, 1, 2)]⟩
  (.node ⟨7433831871304980212936333041, [(170057, 1, 2), (7937, 1, 2), (2657, 1, 2), (29, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨14518230822345220150035470161, [(5011790738393, 1, 2), (45013, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨87575516285923735852545038641, [(209255246392921, 1, 2), (2045753, 1, 2)]⟩
  (.node ⟨39846790905082125953947323601, [(582704497, 1, 2), (8400901, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨524396077217672449293763039201, [(176847449, 1, 2), (2895449, 1, 2), (37649, 1, 2)]⟩
  (.node ⟨195000218662521871500349980001, [(6942438913, 1, 2), (12495001, 1, 2)]⟩
  (.node ⟨180515049583689406175358304801, [(2042497409, 1, 2), (147089, 1, 2), (42409, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨477403877892627710415587657761, [(28739489665793, 1, 2), (15629641, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨641199135402615924239606983201, [(176007188353, 1, 2), (989753, 1, 2)]⟩
  (.node ⟨551695542243992516533522242001, [(590809, 1, 2), (129641, 1, 2), (19681, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes122 : Table :=
  (.node ⟨97481509679288281, [(677, 1, 2), (173, 1, 2), (103, 1, 2), (79, 1, 2)]⟩
  (.node ⟨78617056488524881, [(99881, 1, 2), (3319, 1, 2)]⟩
  (.node ⟨75261062289366241, [(38797181, 1, 2), (1231, 1, 2)]⟩
  (.node ⟨71865926919932641, [(3313, 1, 2), (1973, 1, 2), (1217, 1, 2)]⟩
  (.node ⟨69850096124591161, [(2198617, 1, 2), (1381, 1, 2)]⟩
  (.node ⟨68876574388029697, [(41070301, 1, 2), (26309, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨70867243266767641, [(37647641, 1, 2), (109, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨73533781450172161, [(2949953, 1, 2), (9791, 1, 2)]⟩
  (.node ⟨71954549982376921, [(12829, 1, 2), (9739, 1, 2), (2957, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨76491232453806721, [(39112973, 1, 2), (2, 7, 7)]⟩
  (.node ⟨75720623720605921, [(3797, 1, 2), (1409, 1, 2), (277, 1, 2)]⟩
  (.node ⟨75444635098595881, [(194222341, 1, 2), (379, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨76089785592102001, [(195051001, 1, 2), (823, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨77893132850970361, [(39469769, 1, 2), (4967, 1, 2)]⟩
  (.node ⟨77799077961890521, [(1323689, 1, 2), (9931, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨86577594720439201, [(3557, 1, 2), (2017, 1, 2), (47, 1, 2)]⟩
  (.node ⟨82626504764061961, [(2269, 1, 2), (1949, 1, 2), (631, 1, 2)]⟩
  (.node ⟨80227050521683801, [(33893, 1, 2), (3967, 1, 2), (137, 1, 2)]⟩
  (.node ⟨78996752805996481, [(4861, 1, 2), (3323, 1, 2), (89, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨81433533430131121, [(18329, 1, 2), (109, 1, 2), (101, 1, 2), (3, 4, 2)]⟩
  .empty
  .empty))
  (.node ⟨83561974488488761, [(354253, 1, 2), (919, 1, 2)]⟩
  (.node ⟨82804122356552521, [(40694993, 1, 2), (41, 2, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨94473699379000801, [(27397, 1, 2), (7933, 1, 2), (1303, 1, 2)]⟩
  (.node ⟨92638439795942041, [(2273, 1, 2), (653, 1, 2), (41, 1, 2), (29, 1, 2)]⟩
  (.node ⟨91450492318822801, [(43669, 1, 2), (4099, 1, 2), (277, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨93067838440491241, [(2423789, 1, 2), (577, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨96262544058111241, [(43877681, 1, 2), (5237, 1, 2)]⟩
  (.node ⟨96115571356720921, [(219220861, 1, 2), (19, 2, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨111134611024594081, [(4409, 1, 2), (17, 2, 2), (59, 1, 2), (47, 1, 2)]⟩
  (.node ⟨103285016374528561, [(41161, 1, 2), (5521, 1, 2), (41, 1, 2)]⟩
  (.node ⟨101513659472104921, [(10613, 1, 2), (6961, 1, 2), (6473, 1, 2)]⟩
  (.node ⟨98337911994976681, [(10529, 1, 2), (17, 2, 2), (233, 1, 2)]⟩
  (.node ⟨97555756553387761, [(44171429, 1, 2), (113, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨100408707336843361, [(3769, 1, 2), (269, 1, 2), (73, 1, 2), (7, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨102473502075855721, [(45271073, 1, 2), (10639, 1, 2)]⟩
  (.node ⟨101896783675415041, [(84697, 1, 2), (3541, 1, 2), (2, 9, 7)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨107175836982050761, [(46298129, 1, 2), (163, 1, 2)]⟩
  (.node ⟨104530865945085361, [(45723269, 1, 2), (10691, 1, 2)]⟩
  (.node ⟨103712013900117481, [(17516857, 1, 2), (3557, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨104687385861082081, [(228787441, 1, 2), (191, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨110073813733782121, [(2635949, 1, 2), (10831, 1, 2)]⟩
  (.node ⟨108617576791788121, [(233042461, 1, 2), (257, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨119986156100478361, [(433513, 1, 2), (503, 1, 2), (113, 1, 2)]⟩
  (.node ⟨116638959572791921, [(2841109, 1, 2), (67, 1, 2), (41, 1, 2)]⟩
  (.node ⟨112657403618905081, [(34673, 1, 2), (3631, 1, 2), (37, 2, 2)]⟩
  (.node ⟨111667875710671321, [(3623, 1, 2), (1873, 1, 2), (1087, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨114865898111647801, [(9586069, 1, 2), (421, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨117960755103192721, [(242858761, 1, 2), (3673, 1, 2)]⟩
  (.node ⟨117704051374317721, [(3732221, 1, 2), (5507, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨129126936748274401, [(68213, 1, 2), (1409, 1, 2), (17, 2, 2)]⟩
  (.node ⟨123449180652959881, [(859669, 1, 2), (5573, 1, 2)]⟩
  (.node ⟨122477361974861041, [(251233, 1, 2), (227, 1, 2), (197, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨124739036845897801, [(1036261, 1, 2), (241, 1, 2), (151, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨132271295872317841, [(257168521, 1, 2), (3, 4, 2)]⟩
  (.node ⟨130923378346174441, [(807113, 1, 2), (11311, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes121 : Table := .node ⟨133676618486509321, [(38953, 1, 2), (11369, 1, 2)]⟩ primes122 primes123

def primes120 : Table := .node ⟨664553805143167296663260517841, [(763937, 1, 2), (199729, 1, 2), (81937, 1, 2)]⟩ primes121 primes124

def primes119 : Table :=
  (.node ⟨48057785678360461, [(219220861, 1, 2)]⟩
  (.node ⟨38269461784221361, [(8317, 1, 2), (433, 1, 2), (353, 1, 2)]⟩
  (.node ⟨33839582014899781, [(23581, 1, 2), (269, 1, 2), (139, 1, 2)]⟩
  (.node ⟨32694334184675281, [(2953, 1, 2), (1999, 1, 2), (1493, 1, 2)]⟩
  (.node ⟨31771943638699321, [(475621, 1, 2), (467, 1, 2)]⟩
  (.node ⟨31057639186069081, [(3947, 1, 2), (1657, 1, 2), (877, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨32433416803940881, [(576221, 1, 2), (101, 1, 2), (79, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨33270576998314921, [(67141, 1, 2), (2677, 1, 2), (113, 1, 2)]⟩
  (.node ⟨32825381642977201, [(2957, 1, 2), (1733, 1, 2), (151, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨36943373958263281, [(22409, 1, 2), (8243, 1, 2), (1213, 1, 2)]⟩
  (.node ⟨36319946245508161, [(26951789, 1, 2), (8209, 1, 2)]⟩
  (.node ⟨34890255177440041, [(1013, 1, 2), (293, 1, 2), (239, 1, 2), (89, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨36355356585938041, [(336221, 1, 2), (821, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨37994110017016441, [(451901, 1, 2), (2767, 1, 2)]⟩
  (.node ⟨37321262191940641, [(42569, 1, 2), (3209, 1, 2), (1033, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨43587901892314561, [(1736797, 1, 2), (179, 1, 2)]⟩
  (.node ⟨40796190524863801, [(2789, 1, 2), (1249, 1, 2), (313, 1, 2)]⟩
  (.node ⟨38880501960636601, [(29837, 1, 2), (4673, 1, 2), (167, 1, 2)]⟩
  (.node ⟨38806049461924681, [(139294741, 1, 2), (1669, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨40507300898035441, [(142315321, 1, 2), (241, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨42224240735421841, [(2131, 1, 2), (947, 1, 2), (241, 1, 2)]⟩
  (.node ⟨40989640203149041, [(11012317, 1, 2), (8461, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨46712577846836761, [(302629, 1, 2), (8741, 1, 2)]⟩
  (.node ⟨44076990507992161, [(381629, 1, 2), (1723, 1, 2)]⟩
  (.node ⟨43831934572280401, [(2633, 1, 2), (1229, 1, 2), (239, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨44158903703650321, [(202717, 1, 2), (733, 1, 2), (431, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨47768796540708361, [(321301, 1, 2), (293, 1, 2), (149, 1, 2)]⟩
  (.node ⟨47313961996071721, [(3751421, 1, 2), (877, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨55501793790548041, [(9127, 1, 2), (1697, 1, 2), (677, 1, 2)]⟩
  (.node ⟨51978353026410593, [(4568262893, 1, 2)]⟩
  (.node ⟨50499033038060521, [(31780193, 1, 2), (4457, 1, 2)]⟩
  (.node ⟨49152991377773401, [(216233, 1, 2), (233, 1, 2), (227, 1, 2)]⟩
  (.node ⟨48864932246326561, [(58129, 1, 2), (2689, 1, 2), (421, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨50002315757418961, [(31623509, 1, 2), (523, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨51457577864487121, [(277993, 1, 2), (2239, 1, 2)]⟩
  (.node ⟨50844529251794881, [(1987431097, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨54751535040787681, [(13093, 1, 2), (12637, 1, 2), (379, 1, 2)]⟩
  (.node ⟨53038358888067841, [(237733, 1, 2), (1289, 1, 2)]⟩
  (.node ⟨52265432972542681, [(45723269, 1, 2), (10691, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨54487151464989361, [(43933, 1, 2), (757, 1, 2), (17, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨55137809048898721, [(3037, 1, 2), (2357, 1, 2), (193, 1, 2)]⟩
  (.node ⟨55065227475954961, [(33185909, 1, 2), (9109, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨58478938798060201, [(1321, 1, 2), (281, 1, 2), (241, 1, 2), (101, 1, 2)]⟩
  (.node ⟨57723691462594561, [(2, 12, 7), (853, 1, 2), (709, 1, 2)]⟩
  (.node ⟨56728103242873441, [(33683261, 1, 2), (37, 1, 2)]⟩
  (.node ⟨55567305512297041, [(4409, 1, 2), (17, 2, 2), (59, 1, 2), (47, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨56901394289631361, [(9781, 1, 2), (3449, 1, 2), (3061, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨57949492876619401, [(13381, 1, 2), (12721, 1, 2), (659, 1, 2)]⟩
  (.node ⟨57798885145375921, [(13076797, 1, 2), (461, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨67679164029799561, [(23581, 1, 2), (269, 1, 2), (139, 1, 2)]⟩
  (.node ⟨66836301629497441, [(10753313, 1, 2), (3187, 1, 2)]⟩
  (.node ⟨63785990583592201, [(4937, 1, 2), (859, 1, 2), (593, 1, 2)]⟩
  .empty
  .empty)
  .empty)
  (.node ⟨68387617789556161, [(25121, 1, 2), (641, 1, 2), (601, 1, 2)]⟩
  (.node ⟨68046869435252401, [(6653, 1, 2), (7, 4, 2), (1109, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes118 : Table :=
  (.node ⟨20197953209277121, [(13249, 1, 2), (443, 1, 2), (139, 1, 2)]⟩
  (.node ⟨14819643154765441, [(3, 8, 2), (5189, 1, 2), (313, 1, 2)]⟩
  (.node ⟨12751049928712681, [(7349, 1, 2), (3, 5, 2), (89, 1, 2)]⟩
  (.node ⟨12360089452881721, [(78613261, 1, 2), (6269, 1, 2)]⟩
  (.node ⟨11552644640993041, [(343901, 1, 2), (137, 1, 2), (67, 1, 2)]⟩
  (.node ⟨11263053934587001, [(5113, 1, 2), (1129, 1, 2), (1021, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨11947409209750561, [(6217, 1, 2), (193, 1, 2), (101, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨12534493537154161, [(2437, 1, 2), (233, 1, 2), (11, 2, 2), (89, 1, 2)]⟩
  (.node ⟨12478802442808561, [(2723789, 1, 2), (1571, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨13518502117695121, [(2137, 1, 2), (1153, 1, 2), (1097, 1, 2)]⟩
  (.node ⟨12840076280289481, [(190321, 1, 2), (6329, 1, 2)]⟩
  (.node ⟨12815750282165641, [(16009841, 1, 2), (3163, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨13019526703515841, [(949213, 1, 2), (397, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨14023013533204681, [(4925573, 1, 2), (719, 1, 2)]⟩
  (.node ⟨13588840123163581, [(116571181, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨18159973122754081, [(26951789, 1, 2), (8209, 1, 2)]⟩
  (.node ⟨16790348869318081, [(40813, 1, 2), (967, 1, 2), (449, 1, 2)]⟩
  (.node ⟨16455512622854761, [(90706981, 1, 2), (449, 1, 2)]⟩
  (.node ⟨15962679596001361, [(17867669, 1, 2), (557, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨16494642902380921, [(1068409, 1, 2), (1123, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨17271726138399361, [(401, 1, 2), (293, 1, 2), (277, 1, 2), (229, 1, 2)]⟩
  (.node ⟨17090013057185641, [(23917, 1, 2), (773, 1, 2), (523, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨19005747554653081, [(19496537, 1, 2), (3491, 1, 2)]⟩
  (.node ⟨18520450627348321, [(19246013, 1, 2), (991, 1, 2)]⟩
  (.node ⟨18177678292969021, [(336221, 1, 2), (821, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨18997055008508221, [(451901, 1, 2), (2767, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨19689925038728881, [(15737, 1, 2), (7043, 1, 2), (587, 1, 2)]⟩
  (.node ⟨19367647191245641, [(1549, 1, 2), (167, 1, 2), (101, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨24836641950375841, [(8572117, 1, 2), (1493, 1, 2)]⟩
  (.node ⟨23075459387433601, [(148157, 1, 2), (349, 1, 2), (229, 1, 2)]⟩
  (.node ⟨21066435010829521, [(1207429, 1, 2), (199, 1, 2)]⟩
  (.node ⟨20797181450567761, [(14401, 1, 2), (193, 1, 2), (97, 1, 2)]⟩
  (.node ⟨20576708324788201, [(7121, 1, 2), (1187, 1, 2), (677, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨20925630814002241, [(15773, 1, 2), (7151, 1, 2), (1297, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨21865696151655721, [(1201, 1, 2), (1033, 1, 2), (241, 1, 2)]⟩
  (.node ⟨21112120367710921, [(2131, 1, 2), (947, 1, 2), (241, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨24164797191362521, [(11813, 1, 2), (1861, 1, 2), (353, 1, 2)]⟩
  (.node ⟨23685980859359041, [(21765101, 1, 2), (2459, 1, 2)]⟩
  (.node ⟨23341091652240601, [(10729, 1, 2), (10069, 1, 2), (7349, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨23879229634296961, [(21853709, 1, 2), (389, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨24505579635349441, [(3469, 1, 2), (1877, 1, 2), (173, 1, 2)]⟩
  (.node ⟨24432466123163281, [(58129, 1, 2), (2689, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨27320354289948721, [(501617, 1, 2), (233, 1, 2), (139, 1, 2)]⟩
  (.node ⟨26598550862505481, [(13309, 1, 2), (3797, 1, 2), (2531, 1, 2)]⟩
  (.node ⟨25422264625897441, [(1987431097, 1, 2)]⟩
  (.node ⟨25197944927651761, [(14057, 1, 2), (1873, 1, 2), (1597, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨25522399569191761, [(112965481, 1, 2), (1879, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨27177680246327161, [(116571181, 1, 2), (509, 1, 2)]⟩
  (.node ⟨26922276028757761, [(23204429, 1, 2), (2539, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨29924580328228081, [(43177, 1, 2), (2833, 1, 2), (79, 1, 2)]⟩
  (.node ⟨28837694485913041, [(649073, 1, 2), (149, 1, 2), (41, 1, 2)]⟩
  (.node ⟨28807932306118201, [(4800661, 1, 2), (1291, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨29619638362111201, [(3389, 1, 2), (269, 1, 2), (241, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨30216450359571841, [(536749, 1, 2), (229, 1, 2), (2, 7, 11)]⟩
  (.node ⟨30077931268410121, [(28069, 1, 2), (257, 1, 2), (191, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes117 : Table := .node ⟨30947617292962921, [(33941, 1, 2), (3943, 1, 2), (733, 1, 2)]⟩ primes118 primes119

def primes116 : Table :=
  (.node ⟨5753152807483801, [(5179, 1, 2), (1301, 1, 2), (863, 1, 2)]⟩
  (.node ⟨4057120416902281, [(74941, 1, 2), (601, 1, 2), (113, 1, 2)]⟩
  (.node ⟨3290486292180361, [(57362761, 1, 2)]⟩
  (.node ⟨2975373806052961, [(4391, 1, 2), (41, 2, 2), (353, 1, 2)]⟩
  (.node ⟨2855280128463001, [(302273, 1, 2), (5, 3, 2), (53, 1, 2)]⟩
  (.node ⟨2820172147445273, [(2256259, 1, 2), (318211, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2905533969095161, [(21401, 1, 2), (137, 1, 2), (97, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3051986019891121, [(90217, 1, 2), (491, 1, 2), (433, 1, 2)]⟩
  (.node ⟨3024456724303561, [(175961, 1, 2), (4409, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨3624199422112921, [(500809, 1, 2), (769, 1, 2)]⟩
  (.node ⟨3540100393778521, [(647261, 1, 2), (2293, 1, 2)]⟩
  (.node ⟨3379282250809561, [(4253, 1, 2), (2267, 1, 2), (1933, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3596001764936881, [(2689, 1, 2), (1213, 1, 2), (1151, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3757987324633921, [(487049, 1, 2), (97, 1, 2), (89, 1, 2)]⟩
  (.node ⟨3712986807489961, [(141269, 1, 2), (211, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨4934325981852961, [(26633, 1, 2), (373, 1, 2), (151, 1, 2)]⟩
  (.node ⟨4685693170329121, [(4919, 1, 2), (2549, 1, 2), (1117, 1, 2)]⟩
  (.node ⟨4384630176930121, [(42373, 1, 2), (1613, 1, 2)]⟩
  (.node ⟨4348533989850593, [(135891687182831, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨4464920976830641, [(47248921, 1, 2), (4861, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4847769586916521, [(9846593, 1, 2), (827, 1, 2)]⟩
  (.node ⟨4777801923583681, [(5501, 1, 2), (4943, 1, 2), (1777, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨5363510095413121, [(1609, 1, 2), (727, 1, 2), (157, 1, 2)]⟩
  (.node ⟨5283850199030521, [(51399661, 1, 2), (13, 2, 2)]⟩
  (.node ⟨5184499405707481, [(572069, 1, 2), (1009, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨5334057667895881, [(5081, 1, 2), (457, 1, 2), (233, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨5722108692783601, [(164581, 1, 2), (5171, 1, 2)]⟩
  (.node ⟨5603542539258721, [(3113633, 1, 2), (643, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨7859170618275241, [(91513, 1, 2), (509, 1, 2), (311, 1, 2)]⟩
  (.node ⟨6906181969687193, [(863272746210899, 1, 2)]⟩
  (.node ⟨6580972584360721, [(57362761, 1, 2), (103, 1, 2)]⟩
  (.node ⟨6343408229110681, [(23417, 1, 2), (379, 1, 2), (61, 1, 2)]⟩
  (.node ⟨5910272411592121, [(401, 1, 2), (241, 1, 2), (229, 1, 2), (197, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨6386552357910961, [(26693, 1, 2), (1063, 1, 2), (443, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨6690134886869857, [(28537, 1, 2), (1033, 1, 2), (353, 1, 2)]⟩
  (.node ⟨6610513984143721, [(4937, 1, 2), (1787, 1, 2), (383, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨7636958436180361, [(12358769, 1, 2), (397, 1, 2)]⟩
  (.node ⟨7026175552827857, [(688729, 1, 2), (209669, 1, 2)]⟩
  (.node ⟨7013979965208361, [(7933, 1, 2), (5441, 1, 2), (1493, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨7154229253842481, [(11961797, 1, 2), (1823, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨7675501048251961, [(661, 1, 2), (149, 1, 2), (11, 2, 3), (53, 1, 2)]⟩
  (.node ⟨7642455616764961, [(13577, 1, 2), (157, 1, 2), (139, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨9782917510664521, [(138493, 1, 2), (2957, 1, 2)]⟩
  (.node ⟨8754160071371041, [(13231901, 1, 2), (719, 1, 2)]⟩
  (.node ⟨8300542910365201, [(3169, 1, 2), (701, 1, 2), (227, 1, 2)]⟩
  (.node ⟨8114917417192081, [(12739637, 1, 2), (83, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨8584929550524241, [(147229, 1, 2), (97, 1, 2), (89, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨9424009690635961, [(19697, 1, 2), (101, 1, 2), (41, 1, 2), (31, 1, 2)]⟩
  (.node ⟨9156656377851361, [(13532669, 1, 2), (727, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨10496464624609081, [(14488937, 1, 2), (463, 1, 2)]⟩
  (.node ⟨10036810828112641, [(1669, 1, 2), (653, 1, 2), (541, 1, 2)]⟩
  (.node ⟨9796158916449361, [(69986281, 1, 2), (13, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨10288354162394101, [(7121, 1, 2), (1187, 1, 2), (677, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨10721487611254201, [(15749, 1, 2), (4649, 1, 2), (2017, 1, 2)]⟩
  (.node ⟨10533217505414761, [(1207429, 1, 2), (199, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes115 : Table :=
  (.node ⟨1427640064231501, [(302273, 1, 2), (5, 3, 2)]⟩
  (.node ⟨1012980702041881, [(252869, 1, 2), (89, 1, 2), (61, 1, 2)]⟩
  (.node ⟨897693909133141, [(29961541, 1, 2)]⟩
  (.node ⟨799213353474121, [(577, 1, 2), (13, 2, 3), (109, 1, 2), (41, 1, 2)]⟩
  (.node ⟨744073986231721, [(316201, 1, 2), (1553, 1, 2)]⟩
  (.node ⟨738340259307601, [(19213801, 1, 2), (1033, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨769306941539281, [(3697, 1, 2), (1061, 1, 2), (101, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨863272746210899, [(6442333926947, 1, 2)]⟩
  (.node ⟨827904823636441, [(1196813, 1, 2), (1063, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨959708914083961, [(21905581, 1, 2), (1103, 1, 2)]⟩
  (.node ⟨931027281654751, [(272693, 1, 2), (7307, 1, 2)]⟩
  (.node ⟨908566414160641, [(9377, 1, 2), (2273, 1, 2), (653, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨952768151848801, [(873049, 1, 2), (367, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨983588121141113, [(122948515142639, 1, 2)]⟩
  (.node ⟨983118942141481, [(9173, 1, 2), (3329, 1, 2), (2417, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨1227478418622721, [(41777, 1, 2), (593, 1, 2), (2, 8, 7)]⟩
  (.node ⟨1137962179404601, [(954133, 1, 2), (1151, 1, 2)]⟩
  (.node ⟨1107771663593033, [(540557, 1, 2), (98867, 1, 2)]⟩
  (.node ⟨1064673544616401, [(922897, 1, 2), (283, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1113125340975961, [(1814737, 1, 2), (229, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1216807507245697, [(3168769550119, 1, 2)]⟩
  (.node ⟨1201186147014001, [(845069, 1, 2), (389, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1379123153171041, [(46477, 1, 2), (3623, 1, 2)]⟩
  (.node ⟨1277038707985081, [(11117, 1, 2), (2273, 1, 2), (1777, 1, 2)]⟩
  (.node ⟨1243421160158273, [(188625782791, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1290021770434321, [(4093, 1, 2), (509, 1, 2), (3, 4, 2)]⟩
  .empty
  .empty))
  (.node ⟨1426927316116681, [(437881, 1, 2), (61, 1, 2), (43, 1, 2)]⟩
  (.node ⟨1383696091454041, [(281, 1, 2), (193, 1, 2), (97, 1, 2), (7, 2, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨2126889500874337, [(223788878459, 1, 2)]⟩
  (.node ⟨1810277568880201, [(1203421, 1, 2), (431, 1, 2)]⟩
  (.node ⟨1701445250099729, [(192297157561, 1, 2)]⟩
  (.node ⟨1562714086384921, [(9689, 1, 2), (3739, 1, 2), (577, 1, 2)]⟩
  (.node ⟨1513153965674161, [(5501189, 1, 2), (3709, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1653233619284161, [(31769, 1, 2), (223, 1, 2), (181, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1802051729402633, [(578597, 1, 2), (187441, 1, 2)]⟩
  (.node ⟨1795387818266281, [(29961541, 1, 2), (79, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2065463566649761, [(26669, 1, 2), (241, 1, 2), (211, 1, 2)]⟩
  (.node ⟨1915166802258361, [(6869, 1, 2), (281, 1, 2), (53, 1, 2)]⟩
  (.node ⟨1872678935025121, [(6119933, 1, 2), (3911, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1924923108571321, [(15629, 1, 2), (397, 1, 2), (179, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2109087644122681, [(32057, 1, 2), (1013, 1, 2), (79, 1, 2)]⟩
  (.node ⟨2102813713977241, [(6485081, 1, 2), (4027, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨2452812076452961, [(41641, 1, 2), (29, 2, 2), (523, 1, 2)]⟩
  (.node ⟨2342189887957921, [(12841, 1, 2), (197, 1, 2), (47, 1, 2)]⟩
  (.node ⟨2250700503367681, [(2, 14, 11), (8101, 1, 2)]⟩
  (.node ⟨2176886656315321, [(6598313, 1, 2), (677, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2337663371801161, [(34188181, 1, 2), (827, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2434108483333441, [(6977261, 1, 2), (4177, 1, 2)]⟩
  (.node ⟨2389568941285433, [(37578253, 1, 2), (7948643, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2685468135646433, [(2268131871323, 1, 2)]⟩
  (.node ⟨2562458169483721, [(369013, 1, 2), (4231, 1, 2)]⟩
  (.node ⟨2462204190454321, [(349, 1, 2), (281, 1, 2), (113, 1, 2), (71, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2658263686329721, [(60661, 1, 2), (1423, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2772119068924441, [(39733, 1, 2), (937, 1, 2), (863, 1, 2)]⟩
  (.node ⟨2731226460455641, [(6073, 1, 2), (1433, 1, 2), (1217, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes114 : Table := .node ⟨2795321985115441, [(26993, 1, 2), (277, 1, 2), (131, 1, 2)]⟩ primes115 primes116

def primes113 : Table := .node ⟨10892614469218201, [(104089, 1, 2), (3037, 1, 2)]⟩ primes114 primes117

def primes112 : Table := .node ⟨68473004462492281, [(37006217, 1, 2), (9619, 1, 2)]⟩ primes113 primes120

def primes111 : Table :=
  (.node ⟨393631546143841, [(75833, 1, 2), (883, 1, 2)]⟩
  (.node ⟨265642053129601, [(11524801, 1, 2), (7, 4, 3)]⟩
  (.node ⟨224457387568441, [(124633, 1, 2), (1151, 1, 2)]⟩
  (.node ⟨214724284023889, [(497046953759, 1, 2)]⟩
  (.node ⟨199396038533921, [(1246225240837, 1, 2)]⟩
  (.node ⟨197306112896401, [(397297, 1, 2), (743, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨209255246392921, [(2045753, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨220581676562161, [(51229, 1, 2), (191, 1, 2), (79, 1, 2)]⟩
  (.node ⟨217517423692561, [(2617, 1, 2), (797, 1, 2), (761, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨250908874430761, [(3389, 1, 2), (661, 1, 2), (263, 1, 2)]⟩
  (.node ⟨248373928220641, [(11143921, 1, 2), (787, 1, 2)]⟩
  (.node ⟨233702576509601, [(33377, 1, 2), (2293, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨249449312927473, [(1027679, 1, 2), (8117, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨263875895588401, [(8669, 1, 2), (599, 1, 2), (53, 1, 2)]⟩
  (.node ⟨262996126749721, [(1733, 1, 2), (509, 1, 2), (479, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨301887881639401, [(4349, 1, 2), (113, 1, 2), (67, 1, 2)]⟩
  (.node ⟨296083677445561, [(4049, 1, 2), (2467, 1, 2), (601, 1, 2)]⟩
  (.node ⟨278541656474801, [(1206852931, 1, 2)]⟩
  (.node ⟨273092166775501, [(403061, 1, 2), (479, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨290363573577481, [(54521, 1, 2), (491, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨297045182406481, [(823, 1, 2), (617, 1, 2), (193, 1, 2)]⟩
  (.node ⟨296196290951201, [(370245363689, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨362836003386881, [(2709841, 1, 2), (2, 9, 3)]⟩
  (.node ⟨313306010128009, [(35591, 1, 2), (1489, 1, 2)]⟩
  (.node ⟨310753671571201, [(12161, 1, 2), (2, 8, 7), (227, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨362497225684921, [(791933, 1, 2), (1297, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨386545916455921, [(213881, 1, 2), (659, 1, 2)]⟩
  (.node ⟨366781323185041, [(1528255513271, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨557674494389641, [(13997, 1, 2), (1193, 1, 2), (17, 2, 2)]⟩
  (.node ⟨506284233808081, [(3373, 1, 2), (89, 1, 2), (53, 1, 2), (47, 1, 2)]⟩
  (.node ⟨447957552824641, [(14965921, 1, 2), (547, 1, 2)]⟩
  (.node ⟨413952411818221, [(1196813, 1, 2), (1063, 1, 2)]⟩
  (.node ⟨397210669600681, [(83389, 1, 2), (1327, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨429448568047777, [(497046953759, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨504290369799353, [(884136727, 1, 2)]⟩
  (.node ⟨476384075924401, [(873049, 1, 2), (367, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨531886105050721, [(16307761, 1, 2), (571, 1, 2)]⟩
  (.node ⟨521531600863561, [(3229649, 1, 2), (947, 1, 2)]⟩
  (.node ⟨508441691977441, [(18869, 1, 2), (941, 1, 2), (353, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨528170533481401, [(2851, 1, 2), (109, 1, 2), (97, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨546184333551001, [(403061, 1, 2), (479, 1, 2)]⟩
  (.node ⟨534124836879961, [(23857, 1, 2), (1429, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨642129568656337, [(365929, 1, 2), (277, 1, 2)]⟩
  (.node ⟨622047151150921, [(181813, 1, 2), (2969, 1, 2)]⟩
  (.node ⟨590006627222521, [(8941, 1, 2), (977, 1, 2), (293, 1, 2)]⟩
  (.node ⟨562320950066881, [(122393, 1, 2), (193, 1, 2), (181, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨593234558157961, [(2477, 1, 2), (587, 1, 2), (409, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨626612020256017, [(35591, 1, 2), (1489, 1, 2)]⟩
  (.node ⟨623556772613057, [(9743074572079, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨682807963943041, [(1421317, 1, 2), (1013, 1, 2)]⟩
  (.node ⟨677297869872769, [(1430491919, 1, 2)]⟩
  (.node ⟨652765083979321, [(1389697, 1, 2), (601, 1, 2)]⟩
  .empty
  .empty)
  .empty)
  (.node ⟨713463658058341, [(437881, 1, 2), (61, 1, 2)]⟩
  (.node ⟨709070439928489, [(47798987, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes110 : Table :=
  (.node ⟨90024609447481, [(750205078729, 1, 2)]⟩
  (.node ⟨64617490822933, [(94470015823, 1, 2)]⟩
  (.node ⟨60673495204561, [(1153, 1, 2), (281, 1, 2), (83, 1, 2)]⟩
  (.node ⟨58318397584913, [(9092723, 1, 2)]⟩
  (.node ⟨55931745254071, [(173286691, 1, 2)]⟩
  (.node ⟨53021116988881, [(302873, 1, 2), (401, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨56265351793201, [(212161, 1, 2), (181, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨59224208663401, [(147073, 1, 2), (97, 1, 2)]⟩
  (.node ⟨58528427615873, [(517840703, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨63581802698257, [(9257, 1, 2), (1213, 1, 2)]⟩
  (.node ⟨62447565285601, [(2213, 1, 2), (557, 1, 2), (101, 1, 2)]⟩
  (.node ⟨61913992548481, [(1573709, 1, 2), (661, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨62737742813617, [(788429, 1, 2), (4723, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨64124709910321, [(283938673, 1, 2)]⟩
  (.node ⟨63803434067521, [(41, 2, 2), (521, 1, 2), (293, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨74020919361391, [(4049, 1, 2), (2467, 1, 2)]⟩
  (.node ⟨69540172301417, [(8692521537677, 1, 2)]⟩
  (.node ⟨67368757653601, [(232153, 1, 2), (131, 1, 2)]⟩
  (.node ⟨67326956295301, [(11909, 1, 2), (1013, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨67844579873881, [(68521, 1, 2), (853, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨71908457116081, [(3181, 1, 2), (577, 1, 2), (433, 1, 2)]⟩
  (.node ⟨71411395910401, [(239017, 1, 2), (2, 8, 11)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨87691279111433, [(175954057, 1, 2)]⟩
  (.node ⟨81539947625033, [(40153, 1, 2), (6421, 1, 2)]⟩
  (.node ⟨80039702379001, [(593, 1, 2), (229, 1, 2), (127, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨82405696988161, [(2, 10, 11), (199, 1, 2), (157, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨88286578506289, [(613101239627, 1, 2)]⟩
  (.node ⟨88065679279801, [(911, 1, 2), (613, 1, 2), (607, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨134653912590601, [(11909, 1, 2), (1013, 1, 2)]⟩
  (.node ⟨113345813776673, [(9371, 1, 2), (6967, 1, 2)]⟩
  (.node ⟨97721891587321, [(4933, 1, 2), (109, 1, 2), (89, 1, 2)]⟩
  (.node ⟨91002582641521, [(12377, 1, 2), (167, 1, 2), (109, 1, 2)]⟩
  (.node ⟨90804535745041, [(367, 1, 2), (293, 1, 2), (61, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨96636479113981, [(213881, 1, 2), (659, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨106580598600841, [(429413, 1, 2), (191, 1, 2)]⟩
  (.node ⟨98653056448201, [(397297, 1, 2), (743, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨123827985096961, [(1573709, 1, 2), (661, 1, 2)]⟩
  (.node ⟨118424957312521, [(90529, 1, 2), (109, 1, 2), (53, 1, 2)]⟩
  (.node ⟨117702121433161, [(1534289, 1, 2), (653, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨122948515142639, [(9684629, 1, 2), (6347611, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨126597797359321, [(7956061, 1, 2), (997, 1, 2)]⟩
  (.node ⟨124674267053393, [(53961079, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨158119127190961, [(89, 1, 2), (53, 1, 2), (37, 1, 2), (31, 1, 2), (29, 1, 2)]⟩
  (.node ⟨148041838722781, [(4049, 1, 2), (2467, 1, 2), (601, 1, 2)]⟩
  (.node ⟨140325624258601, [(19709, 1, 2), (89, 1, 2), (31, 1, 2)]⟩
  (.node ⟨135891687182831, [(83369133241, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨147096865138001, [(1793864209, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨152204644617121, [(1744733, 1, 2), (2089, 1, 2)]⟩
  (.node ⟨148736558606641, [(1724741, 1, 2), (173, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨185876186068081, [(829, 1, 2), (439, 1, 2), (401, 1, 2)]⟩
  (.node ⟨166686940621921, [(44533, 1, 2), (2137, 1, 2)]⟩
  (.node ⟨159926614941241, [(2297, 1, 2), (229, 1, 2), (151, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨180185667967801, [(2179, 1, 2), (1213, 1, 2), (313, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨193272958227961, [(213881, 1, 2), (659, 1, 2)]⟩
  (.node ⟨191354095529521, [(4357, 1, 2), (449, 1, 2), (79, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes109 : Table := .node ⟨195541310802241, [(1977581, 1, 2), (139, 1, 2)]⟩ primes110 primes111

def primes108 : Table :=
  (.node ⟨24585534687761, [(15791, 1, 2), (887, 1, 2)]⟩
  (.node ⟨14261650399921, [(6529, 1, 2), (409, 1, 2), (17, 2, 2)]⟩
  (.node ⟨10505982511081, [(55901, 1, 2), (107, 1, 2)]⟩
  (.node ⟨10051141173569, [(812173, 1, 2), (17579, 1, 2)]⟩
  (.node ⟨9604671504577, [(32294597, 1, 2)]⟩
  (.node ⟨9374557851361, [(269, 1, 2), (227, 1, 2), (139, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨9743074572079, [(541281920671, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨10455033997201, [(9949, 1, 2), (53, 1, 2), (41, 1, 2)]⟩
  (.node ⟨10311071613961, [(22481, 1, 2), (101, 1, 2), (71, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨11197501421947, [(7829, 1, 2), (3541, 1, 2)]⟩
  (.node ⟨10738518514049, [(6453436607, 1, 2)]⟩
  (.node ⟨10545293908801, [(1733, 1, 2), (67, 1, 2), (2, 6, 13)]⟩
  .empty
  .empty)
  (.node ⟨11126021519009, [(615337, 1, 2), (1657, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨11267035446241, [(3356641, 1, 2)]⟩
  (.node ⟨11206325173457, [(124297, 1, 2), (114997, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨18847211850809, [(54902041, 1, 2)]⟩
  (.node ⟨16631643295889, [(620759, 1, 2), (2843, 1, 2)]⟩
  (.node ⟨15016739919481, [(2740141, 1, 2), (1171, 1, 2)]⟩
  (.node ⟨14812520333161, [(389, 1, 2), (317, 1, 2), (101, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨15787752597781, [(3973381, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨17926928310241, [(6173, 1, 2), (1223, 1, 2)]⟩
  (.node ⟨17751747913681, [(2333, 1, 2), (1277, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨20910067994401, [(9949, 1, 2), (53, 1, 2), (41, 1, 2)]⟩
  (.node ⟨19804564948879, [(1265519, 1, 2), (96601, 1, 2)]⟩
  (.node ⟨19625168885041, [(313, 1, 2), (269, 1, 2), (139, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨20738626694561, [(3359, 1, 2), (1613, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨22534070892481, [(3356641, 1, 2), (3, 4, 3)]⟩
  (.node ⟨21374349993001, [(26153, 1, 2), (1279, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨33117811905137, [(295694749153, 1, 2)]⟩
  (.node ⟨29309380625761, [(1553, 1, 2), (461, 1, 2), (173, 1, 2)]⟩
  (.node ⟨27813574403161, [(3729181, 1, 2), (683, 1, 2)]⟩
  (.node ⟨26141663089921, [(3541, 1, 2), (1021, 1, 2), (269, 1, 2)]⟩
  (.node ⟨25505829270241, [(105337, 1, 2), (11, 3, 2)]⟩
  .empty
  .empty)
  (.node ⟨27087515908081, [(736037, 1, 2), (113, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨28739489665793, [(112263631507, 1, 2)]⟩
  (.node ⟨28720688711041, [(1489, 1, 2), (509, 1, 2), (2, 7, 7)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨32207447120161, [(802589, 1, 2), (109, 1, 2)]⟩
  (.node ⟨31044056330849, [(88193341849, 1, 2)]⟩
  (.node ⟨29383143420833, [(12578400437, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨31575505195561, [(3973381, 1, 2), (1409, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨33033825748201, [(8893, 1, 2), (457, 1, 2), (31, 1, 2)]⟩
  (.node ⟨32790080260849, [(4171231, 1, 2), (163771, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨40446026994001, [(155069, 1, 2), (1499, 1, 2)]⟩
  (.node ⟨33932451766033, [(1738273, 1, 2), (619, 1, 2)]⟩
  (.node ⟨33499739936521, [(577, 1, 2), (173, 1, 2), (53, 1, 2), (41, 1, 2)]⟩
  (.node ⟨33313928494351, [(4590877, 1, 2), (6911, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨33684378826801, [(232153, 1, 2), (131, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨36699563097121, [(856733, 1, 2), (61, 1, 2)]⟩
  (.node ⟨36200596007161, [(1459, 1, 2), (3, 6, 3), (61, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨49326528224101, [(397297, 1, 2), (743, 1, 2)]⟩
  (.node ⟨42134501828417, [(419317, 1, 2), (50647, 1, 2)]⟩
  (.node ⟨41756356141921, [(913853, 1, 2), (1511, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨48021295268249, [(16720506709, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨52021883047529, [(6502735380941, 1, 2)]⟩
  (.node ⟨51841459657681, [(5091241, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes107 : Table :=
  (.node ⟨1357865401169, [(41337841, 1, 2)]⟩
  (.node ⟨943629890113, [(1789, 1, 2), (347, 1, 2), (2, 6, 5)]⟩
  (.node ⟨626473842299, [(1439369, 1, 2)]⟩
  (.node ⟨575792691433, [(29363, 1, 2), (773, 1, 2)]⟩
  (.node ⟨522193388113, [(12101, 1, 2), (1009, 1, 2)]⟩
  (.node ⟨497046953759, [(63609797, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨541281920671, [(99119, 1, 2), (1291, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨613101239627, [(306550619813, 1, 2)]⟩
  (.node ⟨584942360081, [(562444577, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨750205078729, [(724567, 1, 2), (6163, 1, 2)]⟩
  (.node ⟨672424402003, [(3615184957, 1, 2)]⟩
  (.node ⟨667350052001, [(166837513, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨698481658489, [(1531758023, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨857960868433, [(24907, 1, 2), (10711, 1, 2)]⟩
  (.node ⟨781988444737, [(3425447, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨1204746855553, [(33735071, 1, 2)]⟩
  (.node ⟨1079128986241, [(155821, 1, 2), (3607, 1, 2)]⟩
  (.node ⟨1001653675889, [(751, 1, 2), (449, 1, 2), (163, 1, 2)]⟩
  (.node ⟨998278144249, [(3355241, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1011899077639, [(10411127, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1169872046033, [(79561483, 1, 2)]⟩
  (.node ⟨1134065935661, [(8100470969, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1315830670577, [(130331881, 1, 2)]⟩
  (.node ⟨1217290041283, [(8179, 1, 2), (3533, 1, 2)]⟩
  (.node ⟨1213250151073, [(52439927, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1246225240837, [(6043, 1, 2), (1063, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1333136046337, [(662287, 1, 2), (2621, 1, 2)]⟩
  (.node ⟨1315935358273, [(659, 1, 2), (439, 1, 2), (149, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨4846730329313, [(324326173, 1, 2)]⟩
  (.node ⟨1996556288497, [(3355241, 1, 2)]⟩
  (.node ⟨1629070238281, [(509, 2, 2), (859, 1, 2)]⟩
  (.node ⟨1415160686881, [(132607, 1, 2), (7411, 1, 2)]⟩
  (.node ⟨1387554580073, [(57795509, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1528255513271, [(183797, 1, 2), (317, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1852158880337, [(33703, 1, 2), (1097, 1, 2)]⟩
  (.node ⟨1669182910849, [(80933, 1, 2), (17903, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨3185104894033, [(109318537, 1, 2)]⟩
  (.node ⟨2458189200641, [(656119, 1, 2), (2927, 1, 2)]⟩
  (.node ⟨2268131871323, [(1134065935661, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3168769550119, [(11678311, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3703130083291, [(389, 1, 2), (317, 1, 2), (101, 1, 2)]⟩
  (.node ⟨3221166963473, [(696619153, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨6502735380941, [(325136769047, 1, 2)]⟩
  (.node ⟨6188279258017, [(33623, 1, 2), (13597, 1, 2)]⟩
  (.node ⟨5379395216023, [(298855289779, 1, 2)]⟩
  (.node ⟨5011790738393, [(626473842299, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨6174243100657, [(1093, 1, 2), (1019, 1, 2), (281, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨6496946661089, [(363201401, 1, 2)]⟩
  (.node ⟨6442333926947, [(3221166963473, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨8692521537677, [(209813, 1, 2), (154589, 1, 2)]⟩
  (.node ⟨7406260166581, [(389, 1, 2), (317, 1, 2), (101, 1, 2)]⟩
  (.node ⟨6536780898209, [(34819, 1, 2), (229, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨8270535090449, [(30406379009, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨9084272768177, [(1141027, 1, 2), (4831, 1, 2)]⟩
  (.node ⟨8982398331281, [(113189, 1, 2), (2909, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes106 : Table := .node ⟨9103581088549, [(14313806743, 1, 2)]⟩ primes107 primes108

def primes105 : Table := .node ⟨52625684652841, [(1601, 1, 2), (1489, 1, 2), (89, 1, 2)]⟩ primes106 primes109

def primes104 : Table :=
  (.node ⟨95068962337, [(1567, 1, 2), (1213, 1, 2)]⟩
  (.node ⟨34292348561, [(428654357, 1, 2)]⟩
  (.node ⟨20998696337, [(249367, 1, 2)]⟩
  (.node ⟨14339199713, [(17, 3, 2), (409, 1, 2)]⟩
  (.node ⟨13700748337, [(25948387, 1, 2)]⟩
  (.node ⟨12578400437, [(26425211, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨14313806743, [(2385634457, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨16720506709, [(7784221, 1, 2)]⟩
  (.node ⟨14955658097, [(934728631, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨31604019961, [(263366833, 1, 2)]⟩
  (.node ⟨28067883521, [(10964017, 1, 2)]⟩
  (.node ⟨26961096401, [(49891, 1, 2), (193, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨30406379009, [(41617, 1, 2), (1427, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨33419729041, [(3763483, 1, 2)]⟩
  (.node ⟨31665987809, [(5939, 1, 2), (1831, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨69312563009, [(503, 1, 2), (379, 1, 2), (2, 6, 3)]⟩
  (.node ⟨43378758673, [(12728509, 1, 2)]⟩
  (.node ⟨38877645977, [(373823519, 1, 2)]⟩
  (.node ⟨36688123001, [(10211, 1, 2), (3593, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨39802125367, [(9029, 1, 2), (6619, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨46280670461, [(6983, 1, 2), (193, 1, 2)]⟩
  (.node ⟨43666227713, [(2609, 1, 2), (2, 9, 3)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨83369133241, [(1073791, 1, 2)]⟩
  (.node ⟨79522749457, [(9576439, 1, 2)]⟩
  (.node ⟨70346696753, [(76561, 1, 2), (57427, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨80798563873, [(21580813, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨94470015823, [(1277, 1, 2), (863, 1, 2)]⟩
  (.node ⟨88193341849, [(2366209, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨192297157561, [(8693, 1, 2), (1429, 1, 2)]⟩
  (.node ⟨126600986513, [(7904657, 1, 2)]⟩
  (.node ⟨112263631507, [(159919703, 1, 2)]⟩
  (.node ⟨102000599297, [(1481189, 1, 2)]⟩
  (.node ⟨96350825561, [(461, 1, 2), (97, 1, 2), (83, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨111237056321, [(26739677, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨115189835041, [(1632509, 1, 2)]⟩
  (.node ⟨112473043121, [(9749, 1, 2), (499, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨167640365953, [(145521151, 1, 2)]⟩
  (.node ⟨136309868281, [(14023649, 1, 2)]⟩
  (.node ⟨133102200929, [(4159443779, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨145303679569, [(1500823, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨188625782791, [(2095842031, 1, 2)]⟩
  (.node ⟨176007188353, [(458352053, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨295694749153, [(10333, 1, 2), (3011, 1, 2)]⟩
  (.node ⟨223788878459, [(6582025837, 1, 2)]⟩
  (.node ⟨197159852993, [(2221069, 1, 2)]⟩
  (.node ⟨192372317393, [(26227, 1, 2), (743, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨220778013697, [(984491, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨272619736561, [(14023649, 1, 2)]⟩
  (.node ⟨244730736449, [(11987203, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨370245363689, [(46280670461, 1, 2)]⟩
  (.node ⟨306550619813, [(7320437, 1, 2)]⟩
  (.node ⟨298855289779, [(1346194999, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨325136769047, [(250979, 1, 2), (1399, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨467039950961, [(622189, 1, 2), (853, 1, 2)]⟩
  (.node ⟨430682913889, [(172357, 1, 2), (26029, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes103 : Table :=
  (.node ⟨4159443779, [(297103127, 1, 2)]⟩
  (.node ⟨2078483249, [(1511, 1, 2), (577, 1, 2)]⟩
  (.node ⟨1698591833, [(312701, 1, 2)]⟩
  (.node ⟨1600508729, [(1567, 1, 2), (61, 1, 2)]⟩
  (.node ⟨1464076087, [(6473, 1, 2), (149, 1, 2)]⟩
  (.node ⟨1430491919, [(343373, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1531758023, [(765879011, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1693265081, [(541, 1, 2), (463, 1, 2)]⟩
  (.node ⟨1631846449, [(365557, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2007689329, [(172127, 1, 2)]⟩
  (.node ⟨1793864209, [(95581, 1, 2)]⟩
  (.node ⟨1719919417, [(738797, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1987431097, [(251701, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2076834961, [(2884493, 1, 2)]⟩
  (.node ⟨2042497409, [(5077, 1, 2), (449, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨2581767521, [(166351, 1, 2)]⟩
  (.node ⟨2380648033, [(1180877, 1, 2)]⟩
  (.node ⟨2344780621, [(557, 1, 2), (257, 1, 2)]⟩
  (.node ⟨2095842031, [(10039, 1, 2), (6959, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2352620801, [(367597, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2424659441, [(4937, 1, 2), (877, 1, 2)]⟩
  (.node ⟨2385634457, [(298204307, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨3140373937, [(31051, 1, 2), (7, 2, 2)]⟩
  (.node ⟨3017380369, [(385657, 1, 2)]⟩
  (.node ⟨2857435793, [(178589737, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3058466513, [(191154157, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4077163033, [(8941147, 1, 2)]⟩
  (.node ⟨3615184957, [(17351, 1, 2), (179, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨7928299121, [(14157677, 1, 2)]⟩
  (.node ⟨6345375761, [(733, 1, 2), (449, 1, 2)]⟩
  (.node ⟨4783610033, [(298975627, 1, 2)]⟩
  (.node ⟨4565311649, [(107, 2, 2), (733, 1, 2)]⟩
  (.node ⟨4500075409, [(18517, 1, 2), (83, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨4568262893, [(1142065723, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨6191194241, [(1721, 1, 2), (2, 7, 3)]⟩
  (.node ⟨5193086377, [(7963, 1, 2), (937, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨7224576113, [(12269, 1, 2), (149, 1, 2)]⟩
  (.node ⟨6582025837, [(624007, 1, 2)]⟩
  (.node ⟨6453436607, [(189806959, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨6942438913, [(4519817, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨7693682449, [(231961, 1, 2)]⟩
  (.node ⟨7565999137, [(290821, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨9034345249, [(41149, 1, 2), (2287, 1, 2)]⟩
  (.node ⟨8616112513, [(1033, 1, 2), (2, 7, 5)]⟩
  (.node ⟨8185970321, [(90313, 1, 2), (103, 1, 2)]⟩
  (.node ⟨8100470969, [(879721, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨8447888417, [(68767, 1, 2), (349, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨8869805761, [(37, 2, 2), (397, 1, 2)]⟩
  (.node ⟨8857593881, [(221439847, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨10163942329, [(1621, 1, 2), (307, 1, 2)]⟩
  (.node ⟨9786991099, [(24345749, 1, 2)]⟩
  (.node ⟨9435632369, [(4501733, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨9848845561, [(1543, 1, 2), (1237, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨11715412409, [(31379, 1, 2), (113, 1, 2)]⟩
  (.node ⟨11515701809, [(88019, 1, 2), (37, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes102 : Table := .node ⟨11948293873, [(4880839, 1, 2)]⟩ primes103 primes104

def primes101 : Table :=
  (.node ⟨582704497, [(2609, 1, 2), (47, 1, 2)]⟩
  (.node ⟨385425217, [(751, 1, 2), (3, 6, 2)]⟩
  (.node ⟨342043969, [(1621, 1, 2), (157, 1, 2)]⟩
  (.node ⟨314476297, [(689641, 1, 2)]⟩
  (.node ⟨305267341, [(353, 1, 2), (71, 1, 2)]⟩
  (.node ⟨303343081, [(3079, 1, 2), (821, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨311975221, [(1249, 1, 2), (181, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨326893681, [(1571, 1, 2), (17, 2, 2)]⟩
  (.node ⟨324326173, [(27027181, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨365000929, [(3802093, 1, 2)]⟩
  (.node ⟨346104289, [(29311, 1, 2)]⟩
  (.node ⟨342104801, [(2389, 1, 2), (179, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨363201401, [(1816007, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨373823519, [(31033, 1, 2)]⟩
  (.node ⟨371221241, [(37573, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨458352053, [(23371, 1, 2)]⟩
  (.node ⟨401906497, [(26497, 1, 2)]⟩
  (.node ⟨393515153, [(1033, 1, 2), (821, 1, 2)]⟩
  (.node ⟨385857281, [(1201, 1, 2), (2, 8, 3)]⟩
  .empty
  .empty)
  (.node ⟨400154129, [(2273603, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨429841729, [(3, 7, 2), (83, 1, 2)]⟩
  (.node ⟨428654357, [(8243353, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨529419377, [(1663, 1, 2), (197, 1, 2)]⟩
  (.node ⟨488991857, [(30561991, 1, 2)]⟩
  (.node ⟨484700737, [(11423, 1, 2), (2, 6, 5)]⟩
  .empty
  .empty)
  (.node ⟨517840703, [(258920351, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨562495447, [(1021, 1, 2), (241, 1, 2)]⟩
  (.node ⟨562444577, [(4001, 1, 2), (191, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨884136727, [(61169, 1, 2)]⟩
  (.node ⟨780228041, [(19505701, 1, 2)]⟩
  (.node ⟨707861009, [(44241313, 1, 2)]⟩
  (.node ⟨609059569, [(22699, 1, 2), (43, 1, 2)]⟩
  (.node ⟨597805009, [(157649, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨696619153, [(4837633, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨765879011, [(87931, 1, 2)]⟩
  (.node ⟨727924601, [(1879, 1, 2), (149, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨843172529, [(11, 3, 2), (17, 2, 2)]⟩
  (.node ⟨792619481, [(19815487, 1, 2)]⟩
  (.node ⟨784978609, [(57787, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨827821249, [(4311569, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨879735377, [(15607, 1, 2), (271, 1, 2)]⟩
  (.node ⟨859683457, [(3, 7, 2), (2, 7, 5)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨1142065723, [(27192041, 1, 2)]⟩
  (.node ⟨997216177, [(171697, 1, 2)]⟩
  (.node ⟨934728631, [(257501, 1, 2)]⟩
  (.node ⟨886331569, [(349, 1, 2), (337, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨988609049, [(17653733, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1083116009, [(10414577, 1, 2)]⟩
  (.node ⟨1020955777, [(311, 1, 2), (2, 7, 5)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1240272601, [(1499, 1, 2), (197, 1, 2)]⟩
  (.node ⟨1161247873, [(3024083, 1, 2)]⟩
  (.node ⟨1146994817, [(719, 1, 2), (2, 7, 3)]⟩
  .empty
  .empty)
  (.node ⟨1206852931, [(503, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨1279290401, [(1811, 1, 2), (883, 1, 2)]⟩
  (.node ⟨1249848737, [(39057773, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes100 : Table :=
  (.node ⟨261541321, [(2287, 1, 2), (953, 1, 2)]⟩
  (.node ⟨240045961, [(313, 1, 2), (83, 1, 2)]⟩
  (.node ⟨228787441, [(191, 1, 2), (31, 1, 2), (23, 1, 2)]⟩
  (.node ⟨219220861, [(19, 2, 2), (349, 1, 2)]⟩
  (.node ⟨213851881, [(383, 1, 2), (47, 1, 2)]⟩
  (.node ⟨212159401, [(3433, 1, 2), (103, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨219011521, [(109, 1, 2), (2, 6, 17), (23, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨221439847, [(97379, 1, 2)]⟩
  (.node ⟨220101181, [(1049, 1, 2), (269, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨231748921, [(2153, 1, 2), (23, 1, 2)]⟩
  (.node ⟨231103501, [(3583, 1, 2), (5, 3, 3)]⟩
  (.node ⟨230667233, [(7208351, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨231576721, [(269, 1, 2), (211, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨236553001, [(2719, 1, 2), (5, 3, 2)]⟩
  (.node ⟨233042461, [(257, 1, 2), (127, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨253147501, [(11251, 1, 2), (5, 4, 2)]⟩
  (.node ⟨245776621, [(739, 1, 3), (241, 1, 2)]⟩
  (.node ⟨240763489, [(358279, 1, 2)]⟩
  (.node ⟨240440521, [(2741, 1, 2), (43, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨242858761, [(3673, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨250186081, [(2237, 1, 2), (233, 1, 2)]⟩
  (.node ⟨247731541, [(359, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨258920351, [(398339, 1, 2)]⟩
  (.node ⟨257168521, [(3, 4, 2), (29, 1, 2), (23, 1, 2)]⟩
  (.node ⟨255809581, [(263, 1, 2), (43, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨258121921, [(541, 1, 2), (71, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨260580769, [(1609, 1, 2), (241, 1, 2)]⟩
  (.node ⟨259213681, [(1423, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨286298521, [(2393, 1, 2), (997, 1, 2)]⟩
  (.node ⟨277042261, [(3923, 1, 2), (107, 1, 2)]⟩
  (.node ⟨266135521, [(769, 1, 2), (103, 1, 2)]⟩
  (.node ⟨263366833, [(77279, 1, 2)]⟩
  (.node ⟨263022769, [(6841, 1, 2), (89, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨263603761, [(89, 1, 2), (43, 1, 2), (41, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨274986641, [(34033, 1, 2)]⟩
  (.node ⟨272354461, [(1667, 1, 2), (389, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨283958281, [(2383, 1, 2), (331, 1, 2)]⟩
  (.node ⟨280566073, [(4231, 1, 2), (307, 1, 2)]⟩
  (.node ⟨280125697, [(364747, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨283938673, [(1103, 1, 2), (173, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨286074553, [(1231, 1, 2), (421, 1, 2)]⟩
  (.node ⟨285820141, [(797, 1, 2), (139, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨296972821, [(2437, 1, 2), (677, 1, 2)]⟩
  (.node ⟨291635401, [(3019, 1, 2), (5, 2, 2)]⟩
  (.node ⟨290188141, [(317, 1, 2), (73, 1, 2)]⟩
  (.node ⟨288024001, [(1091, 1, 2), (5, 3, 2)]⟩
  .empty
  .empty)
  (.node ⟨290911321, [(1723, 1, 2), (67, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨296680441, [(641, 1, 2), (29, 1, 2)]⟩
  (.node ⟨295950121, [(3041, 1, 2), (811, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨298975627, [(146989, 1, 2)]⟩
  (.node ⟨298192621, [(12211, 1, 2), (37, 1, 2)]⟩
  (.node ⟨297103127, [(1123, 1, 2), (739, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨298204307, [(149102153, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨300100501, [(1361, 1, 2), (5, 3, 3)]⟩
  (.node ⟨299365981, [(2447, 1, 2), (2039, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes99 : Table := .node ⟨301867021, [(6143, 1, 2), (3, 3, 2)]⟩ primes100 primes101

def primes98 : Table := .node ⟨1346194999, [(17519, 1, 2), (1423, 1, 2)]⟩ primes99 primes102

def primes97 : Table := .node ⟨476630859169, [(14723, 1, 2), (421, 1, 2)]⟩ primes98 primes105

def primes96 : Table := .node ⟨715078186108193, [(1464076087, 1, 2)]⟩ primes97 primes112

def primes95 : Table :=
  (.node ⟨178589737, [(13, 3, 2), (1129, 1, 2)]⟩
  (.node ⟨167976121, [(79, 1, 2), (47, 1, 2), (29, 1, 2)]⟩
  (.node ⟨164100593, [(603311, 1, 2)]⟩
  (.node ⟨161262841, [(449, 1, 2), (73, 1, 2)]⟩
  (.node ⟨160492441, [(10531, 1, 2), (127, 1, 2)]⟩
  (.node ⟨159919703, [(103979, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨160581121, [(2, 9, 11), (103, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨161802061, [(1499, 1, 2), (257, 1, 2)]⟩
  (.node ⟨161658181, [(3, 5, 3), (37, 1, 2), (31, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨166837513, [(6951563, 1, 2)]⟩
  (.node ⟨166236253, [(152231, 1, 2)]⟩
  (.node ⟨165796129, [(739, 1, 2), (41, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨166549501, [(13, 2, 2), (5, 3, 2)]⟩
  .empty
  .empty))
  (.node ⟨167675201, [(1361, 1, 2), (2, 6, 3)]⟩
  (.node ⟨167463301, [(9151, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨175200481, [(191, 1, 2), (7, 2, 2), (2, 5, 17)]⟩
  (.node ⟨173054753, [(167, 1, 2), (53, 1, 2), (47, 1, 2)]⟩
  (.node ⟨169298401, [(3067, 1, 2), (2, 5, 7)]⟩
  (.node ⟨168893821, [(1021, 1, 2), (919, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨171847261, [(103, 1, 2), (31, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨174449777, [(461, 1, 2), (353, 1, 2)]⟩
  (.node ⟨173286691, [(8147, 1, 2), (709, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨176847449, [(22105931, 1, 2)]⟩
  (.node ⟨175762501, [(5, 5, 2), (109, 1, 2)]⟩
  (.node ⟨175425181, [(1873, 1, 2), (223, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨175954057, [(32297, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨178371481, [(12491, 1, 2), (17, 1, 2)]⟩
  (.node ⟨177830941, [(449, 1, 2), (41, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨192712609, [(751, 1, 2), (3, 6, 2)]⟩
  (.node ⟨187772821, [(9689, 1, 2), (19, 1, 3)]⟩
  (.node ⟨181470301, [(433, 1, 2), (127, 1, 2)]⟩
  (.node ⟨180671041, [(1901, 1, 2), (2, 6, 7)]⟩
  (.node ⟨178812961, [(197, 1, 2), (61, 1, 2), (2, 5, 7)]⟩
  .empty
  .empty)
  (.node ⟨181089481, [(173, 1, 2), (61, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨186418741, [(1931, 1, 2), (1609, 1, 2)]⟩
  (.node ⟨184531261, [(1601, 1, 2), (113, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨190925341, [(3257, 1, 2), (977, 1, 2)]⟩
  (.node ⟨189806959, [(227, 1, 2), (103, 1, 2)]⟩
  (.node ⟨188743021, [(1619, 1, 2), (67, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨190144501, [(199, 1, 2), (5, 3, 2)]⟩
  .empty
  .empty))
  (.node ⟨191277241, [(163, 1, 2), (127, 1, 2)]⟩
  (.node ⟨191154157, [(32443, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨200420221, [(71, 1, 2), (47, 1, 2), (13, 1, 2)]⟩
  (.node ⟨195209041, [(89, 1, 2), (37, 1, 2), (19, 1, 2)]⟩
  (.node ⟨194222341, [(379, 1, 2), (73, 1, 2)]⟩
  (.node ⟨193670881, [(757, 1, 2), (41, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨195051001, [(823, 1, 2), (5, 3, 2)]⟩
  .empty
  .empty))
  (.node ⟨198383281, [(433, 1, 2), (83, 1, 2)]⟩
  (.node ⟨197786161, [(113, 1, 2), (17, 1, 2), (2, 4, 7)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨204306913, [(1481, 1, 2), (479, 1, 2)]⟩
  (.node ⟨202913033, [(97931, 1, 2)]⟩
  (.node ⟨200735729, [(737999, 1, 2)]⟩
  .empty
  .empty)
  .empty)
  (.node ⟨207244441, [(509, 1, 2), (29, 1, 2)]⟩
  (.node ⟨204646681, [(17, 2, 2), (281, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes94 : Table :=
  (.node ⟨132804337, [(395251, 1, 2)]⟩
  (.node ⟨119521261, [(859, 1, 2), (773, 1, 2)]⟩
  (.node ⟨115932721, [(16657, 1, 2)]⟩
  (.node ⟨113847313, [(2371819, 1, 2)]⟩
  (.node ⟨113416861, [(443, 1, 2), (251, 1, 2)]⟩
  (.node ⟨112965481, [(1879, 1, 2), (167, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨113765329, [(953, 1, 2), (829, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨115155241, [(959627, 1, 2)]⟩
  (.node ⟨113869141, [(503, 1, 2), (7, 3, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨116571181, [(509, 1, 2), (347, 1, 2)]⟩
  (.node ⟨116258633, [(28439, 1, 2)]⟩
  (.node ⟨115993169, [(7249573, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨116521231, [(257, 1, 2), (127, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨119489113, [(1659571, 1, 2)]⟩
  (.node ⟨117519781, [(3833, 1, 2), (73, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨126770081, [(2207, 1, 2), (359, 1, 2)]⟩
  (.node ⟨123865771, [(359, 1, 2), (53, 1, 2)]⟩
  (.node ⟨121429381, [(3673, 1, 2), (29, 1, 2)]⟩
  (.node ⟨121373953, [(2, 8, 5), (211, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨123858061, [(787, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨126568289, [(1657, 1, 2), (2, 5, 3)]⟩
  (.node ⟨126420901, [(7951, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨130233661, [(8069, 1, 2), (269, 1, 2)]⟩
  (.node ⟨129460141, [(1609, 1, 2), (149, 1, 2)]⟩
  (.node ⟨128879761, [(536999, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨130052449, [(263, 1, 2), (101, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨132313217, [(147671, 1, 2)]⟩
  (.node ⟨130331881, [(51719, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨145817701, [(3019, 1, 2), (5, 2, 2)]⟩
  (.node ⟨142315321, [(241, 1, 2), (37, 1, 2), (19, 1, 2)]⟩
  (.node ⟨139294741, [(1669, 1, 2), (107, 1, 2)]⟩
  (.node ⟨136438681, [(2753, 1, 2), (59, 1, 2)]⟩
  (.node ⟨133841161, [(409, 1, 2), (101, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨137114137, [(5189, 1, 2), (367, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨141407689, [(1097, 1, 2), (131, 1, 2)]⟩
  (.node ⟨139929721, [(239, 1, 2), (41, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨144201041, [(1802513, 1, 2)]⟩
  (.node ⟨143334449, [(242119, 1, 2)]⟩
  (.node ⟨142910071, [(797, 1, 2), (139, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨144177181, [(1213, 1, 2), (283, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨145521151, [(1433, 1, 2), (677, 1, 2)]⟩
  (.node ⟨145197841, [(8521, 1, 2), (71, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨149489341, [(131, 1, 2), (19, 1, 2), (13, 1, 2)]⟩
  (.node ⟨148588753, [(1049, 1, 2), (227, 1, 2)]⟩
  (.node ⟨147373873, [(3070289, 1, 2)]⟩
  (.node ⟨147215641, [(373, 1, 2), (23, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨148486411, [(2437, 1, 2), (677, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨149102153, [(40429, 1, 2)]⟩
  (.node ⟨148807921, [(620033, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨155038441, [(587, 1, 2), (71, 1, 2)]⟩
  (.node ⟨152233801, [(727, 1, 2), (349, 1, 2)]⟩
  (.node ⟨151710781, [(2903, 1, 2), (67, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨153282541, [(1459, 1, 2), (103, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨156096781, [(631, 1, 2), (31, 1, 2)]⟩
  (.node ⟨155339809, [(124471, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes93 : Table := .node ⟨159329101, [(4463, 1, 2), (5, 2, 2)]⟩ primes94 primes95

def primes92 : Table :=
  (.node ⟨95072251, [(199, 1, 2), (5, 3, 2)]⟩
  (.node ⟨87768001, [(5, 3, 2), (2, 6, 7), (53, 1, 2)]⟩
  (.node ⟨82035241, [(1601, 1, 2), (61, 1, 2)]⟩
  (.node ⟨79717177, [(4793, 1, 2), (3, 3, 3)]⟩
  (.node ⟨79561483, [(1019, 1, 2), (13, 2, 2)]⟩
  (.node ⟨79490729, [(92863, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨79664551, [(4463, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨81769073, [(2141, 1, 2), (31, 1, 2)]⟩
  (.node ⟨81676981, [(83, 1, 2), (71, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨84140743, [(2089, 1, 2), (137, 1, 2)]⟩
  (.node ⟨83459329, [(401, 1, 2), (271, 1, 2)]⟩
  (.node ⟨83118127, [(152231, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨83988061, [(79, 1, 2), (47, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨87302737, [(8539, 1, 2), (71, 1, 2)]⟩
  (.node ⟨85838201, [(461, 1, 2), (7, 2, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨92265631, [(1601, 1, 2), (113, 1, 2)]⟩
  (.node ⟨90706981, [(449, 1, 2), (37, 1, 2)]⟩
  (.node ⟨90237713, [(5639857, 1, 2)]⟩
  (.node ⟨88964461, [(29, 1, 2), (3, 3, 2), (23, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨90335521, [(1901, 1, 2), (2, 5, 7)]⟩
  .empty
  .empty))
  (.node ⟨91336969, [(4079, 1, 2), (311, 1, 2)]⟩
  (.node ⟨91011593, [(1625207, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨94231169, [(736181, 1, 2)]⟩
  (.node ⟨93209371, [(1931, 1, 2), (1609, 1, 2)]⟩
  (.node ⟨93147601, [(853, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨93886411, [(9689, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨95068261, [(383, 1, 2), (197, 1, 2)]⟩
  (.node ⟨94542449, [(5903, 1, 2), (2, 4, 3)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨100238641, [(7079, 1, 2), (59, 1, 2)]⟩
  (.node ⟨96902209, [(12941, 1, 2)]⟩
  (.node ⟨95786641, [(769, 1, 2), (173, 1, 2)]⟩
  (.node ⟨95206201, [(6899, 1, 2), (5, 2, 2)]⟩
  (.node ⟨95182673, [(457609, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨95352833, [(46559, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨96897121, [(6961, 1, 2), (2, 5, 7)]⟩
  (.node ⟨96052681, [(1063, 1, 2), (251, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨98406593, [(4057, 1, 2), (379, 1, 2)]⟩
  (.node ⟨97525501, [(823, 1, 2), (5, 3, 2)]⟩
  (.node ⟨97157521, [(5867, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨97986001, [(2333, 1, 2), (5, 3, 2)]⟩
  .empty
  .empty))
  (.node ⟨100192429, [(397589, 1, 2)]⟩
  (.node ⟨98715301, [(1171, 1, 2), (281, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨105400681, [(11, 2, 2), (61, 1, 2), (17, 1, 2)]⟩
  (.node ⟨103838461, [(1201, 1, 2), (131, 1, 2)]⟩
  (.node ⟨101517001, [(137, 1, 2), (5, 3, 2)]⟩
  (.node ⟨100265513, [(59399, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨103700777, [(67867, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨104965561, [(1811, 1, 2), (23, 1, 2)]⟩
  (.node ⟨103953781, [(103, 1, 2), (89, 1, 2), (3, 4, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨109318537, [(1518313, 1, 2)]⟩
  (.node ⟨109048721, [(1493, 1, 2), (83, 1, 2)]⟩
  (.node ⟨105865801, [(107, 1, 2), (97, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨109209421, [(821, 1, 2), (739, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨110543581, [(1487, 1, 2), (59, 1, 2)]⟩
  (.node ⟨110080303, [(7699, 1, 2), (2383, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes91 : Table :=
  (.node ⟨66712801, [(19, 2, 2), (2, 5, 17)]⟩
  (.node ⟨61929031, [(787, 1, 2), (61, 1, 2)]⟩
  (.node ⟨59306941, [(389, 1, 2), (11, 2, 3)]⟩
  (.node ⟨57795509, [(14448877, 1, 2)]⟩
  (.node ⟨57362761, [(103, 1, 2), (17, 1, 2), (13, 1, 2)]⟩
  (.node ⟨57182929, [(108301, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨57663061, [(179, 1, 2), (59, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨59131649, [(12157, 1, 2)]⟩
  (.node ⟨58772561, [(7, 2, 2), (47, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨59940301, [(73, 1, 2), (5, 2, 3), (23, 1, 2)]⟩
  (.node ⟨59707289, [(4219, 1, 2), (61, 1, 2)]⟩
  (.node ⟨59599457, [(2441, 1, 2), (109, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨59744557, [(1659571, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨61320617, [(619, 1, 2), (61, 1, 2)]⟩
  (.node ⟨60714691, [(3673, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨63405061, [(1877, 1, 2), (563, 1, 2)]⟩
  (.node ⟨62671681, [(463, 1, 2), (2, 6, 11)]⟩
  (.node ⟨62395621, [(1117, 1, 2), (7, 2, 2)]⟩
  (.node ⟨62085689, [(12457, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨62634049, [(326219, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨63210451, [(7951, 1, 2)]⟩
  (.node ⟨63157561, [(1873, 1, 2), (281, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨64673761, [(2011, 1, 2), (67, 1, 2)]⟩
  (.node ⟨63833701, [(269, 1, 2), (113, 1, 2)]⟩
  (.node ⟨63609797, [(836971, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨64173121, [(103, 1, 2), (2, 6, 7), (59, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨66343681, [(443, 1, 2), (2, 8, 7)]⟩
  (.node ⟨64991321, [(313, 1, 2), (179, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨72854521, [(503, 1, 2), (71, 1, 2)]⟩
  (.node ⟨70214609, [(4388413, 1, 2)]⟩
  (.node ⟨69372421, [(151, 1, 2), (31, 1, 2), (19, 1, 2)]⟩
  (.node ⟨68219341, [(2753, 1, 2), (59, 1, 2)]⟩
  (.node ⟨67523821, [(149, 1, 2), (83, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨68667481, [(293, 1, 2), (31, 1, 3)]⟩
  .empty
  .empty))
  (.node ⟨69986281, [(13, 2, 2), (29, 1, 2), (17, 1, 2)]⟩
  (.node ⟨69868021, [(257, 1, 2), (197, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨71628481, [(2, 6, 13), (19, 1, 2), (17, 1, 2)]⟩
  (.node ⟨71157661, [(241, 1, 2), (37, 1, 2)]⟩
  (.node ⟨70232849, [(36887, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨71508841, [(1993, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨72370769, [(2441, 1, 2), (109, 1, 2)]⟩
  (.node ⟨72132061, [(1201, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨74896561, [(211, 1, 2), (29, 1, 2), (17, 1, 2)]⟩
  (.node ⟨73944961, [(2027, 1, 2), (2, 7, 7)]⟩
  (.node ⟨73313941, [(1009, 1, 2), (173, 1, 2)]⟩
  (.node ⟨72908851, [(3019, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨73435081, [(101, 1, 2), (83, 1, 2), (73, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨74744671, [(131, 1, 2), (19, 1, 2), (13, 1, 2)]⟩
  (.node ⟨74669761, [(2357, 1, 2), (2, 6, 7)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨76991641, [(73, 1, 2), (47, 1, 2), (17, 1, 2)]⟩
  (.node ⟨75657301, [(6151, 1, 2), (41, 1, 2)]⟩
  (.node ⟨75411481, [(307, 1, 2), (89, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨76757033, [(181, 1, 2), (79, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨77862721, [(367, 1, 2), (2, 6, 7)]⟩
  (.node ⟨77140621, [(6211, 1, 2), (3, 3, 3)]⟩
  .empty
  .empty)
  .empty)))))

def primes90 : Table := .node ⟨78613261, [(6269, 1, 2), (19, 1, 2)]⟩ primes91 primes92

def primes89 : Table := .node ⟨110870941, [(1489, 1, 2), (73, 1, 2)]⟩ primes90 primes93

def primes88 : Table :=
  (.node ⟨48521101, [(821, 1, 2), (197, 1, 2)]⟩
  (.node ⟨45857129, [(5732141, 1, 2)]⟩
  (.node ⟨44358781, [(277, 1, 2), (157, 1, 2)]⟩
  (.node ⟨43877681, [(419, 1, 2), (17, 1, 3)]⟩
  (.node ⟨43426681, [(197, 1, 2), (167, 1, 2)]⟩
  (.node ⟨43421881, [(1553, 1, 2), (233, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨43651369, [(8539, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨44241313, [(4751, 1, 2), (97, 1, 2)]⟩
  (.node ⟨44171429, [(1051, 1, 2), (79, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨45353491, [(449, 1, 2), (37, 1, 2)]⟩
  (.node ⟨45271073, [(967, 1, 2), (2, 5, 3)]⟩
  (.node ⟨44482231, [(29, 1, 2), (3, 3, 2), (23, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨45306259, [(444179, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨45723269, [(1069, 1, 2), (17, 2, 2)]⟩
  (.node ⟨45496261, [(251, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨46938361, [(173, 1, 2), (19, 1, 2), (17, 1, 2)]⟩
  (.node ⟨46358821, [(107, 1, 2), (83, 1, 2)]⟩
  (.node ⟨46262581, [(229, 1, 2), (37, 1, 2)]⟩
  (.node ⟨46126361, [(641, 1, 2), (257, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨46298129, [(347, 1, 2), (269, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨46528529, [(673, 1, 2), (149, 1, 2)]⟩
  (.node ⟨46378081, [(107, 1, 2), (43, 1, 2), (2, 5, 11)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨47931841, [(89, 1, 2), (2, 6, 7), (17, 1, 2)]⟩
  (.node ⟨47248921, [(4861, 1, 2), (3, 5, 3)]⟩
  (.node ⟨47030393, [(5878799, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨47798987, [(23899493, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨48334849, [(7867, 1, 2)]⟩
  (.node ⟨47960273, [(3761, 1, 2), (797, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨52746721, [(107, 1, 2), (79, 1, 2)]⟩
  (.node ⟨50692381, [(839, 1, 2), (53, 1, 2)]⟩
  (.node ⟨49522073, [(6190259, 1, 2)]⟩
  (.node ⟨48762751, [(823, 1, 2), (5, 3, 2)]⟩
  (.node ⟨48744401, [(3931, 1, 2), (31, 1, 3)]⟩
  .empty
  .empty)
  (.node ⟨49374313, [(8329, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨49755169, [(57587, 1, 2)]⟩
  (.node ⟨49705441, [(103553, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨51521401, [(47, 1, 2), (29, 1, 2), (3, 3, 3)]⟩
  (.node ⟨51123833, [(1879, 1, 2), (179, 1, 2)]⟩
  (.node ⟨50994901, [(101, 1, 2), (3, 3, 3), (5, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨51399661, [(13, 2, 2), (137, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨52439927, [(340519, 1, 2)]⟩
  (.node ⟨52291313, [(3268207, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨55429921, [(3, 4, 2), (47, 1, 2), (2, 5, 11)]⟩
  (.node ⟨54808417, [(14639, 1, 2)]⟩
  (.node ⟨53875937, [(1031, 1, 2), (71, 1, 2)]⟩
  (.node ⟨53261521, [(397, 1, 2), (43, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨53961079, [(39619, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨54902041, [(457517, 1, 2)]⟩
  (.node ⟨54888193, [(2647, 1, 2), (2, 8, 5)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨56190601, [(53, 1, 2), (31, 1, 2), (5, 2, 2)]⟩
  (.node ⟨56063461, [(2647, 1, 2), (353, 1, 2)]⟩
  (.node ⟨55540349, [(2357, 1, 2), (137, 1, 2)]⟩
  .empty
  .empty)
  .empty)
  (.node ⟨56524249, [(107, 1, 2), (29, 1, 2), (23, 1, 2)]⟩
  (.node ⟨56231701, [(26777, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes87 : Table :=
  (.node ⟨37121603, [(1741, 1, 2), (1523, 1, 2)]⟩
  (.node ⟨34066873, [(22531, 1, 2)]⟩
  (.node ⟨33171841, [(443, 1, 2), (2, 7, 7)]⟩
  (.node ⟨32715961, [(809, 1, 2), (337, 1, 2)]⟩
  (.node ⟨32336881, [(2011, 1, 2), (67, 1, 2)]⟩
  (.node ⟨32294597, [(439, 1, 2), (347, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨32554381, [(2017, 1, 2), (269, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨32894161, [(811, 1, 2), (13, 2, 2)]⟩
  (.node ⟨32789017, [(11677, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨33683261, [(367, 1, 2), (353, 1, 2)]⟩
  (.node ⟨33296161, [(977, 1, 2), (71, 1, 2)]⟩
  (.node ⟨33185909, [(1301, 1, 2), (911, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨33328961, [(14879, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨33874681, [(823, 1, 2), (7, 3, 2)]⟩
  (.node ⟨33735071, [(177553, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨35814241, [(2, 5, 13), (19, 1, 2), (17, 1, 2)]⟩
  (.node ⟨35109377, [(1459, 1, 2), (2, 9, 3)]⟩
  (.node ⟨34686121, [(347, 1, 2), (7, 2, 2)]⟩
  (.node ⟨34188181, [(827, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨34708433, [(197207, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨35754421, [(1993, 1, 2), (23, 1, 2)]⟩
  (.node ⟨35540881, [(281, 1, 2), (31, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨36452201, [(182261, 1, 2)]⟩
  (.node ⟨35997473, [(593, 1, 2), (271, 1, 2)]⟩
  (.node ⟨35961377, [(19, 2, 2), (283, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨36066031, [(1201, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨37105489, [(281, 1, 2), (131, 1, 2)]⟩
  (.node ⟨37006217, [(163, 1, 2), (59, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨39469769, [(1987, 1, 2), (191, 1, 2)]⟩
  (.node ⟨38427761, [(9803, 1, 2)]⟩
  (.node ⟨38010481, [(1453, 1, 2), (109, 1, 2)]⟩
  (.node ⟨37578253, [(5059, 1, 2), (619, 1, 2)]⟩
  (.node ⟨37381537, [(79, 1, 2), (53, 1, 2), (2, 5, 5)]⟩
  .empty
  .empty)
  (.node ⟨37647641, [(313, 1, 2), (97, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨38386849, [(1423, 1, 2), (281, 1, 2)]⟩
  (.node ⟨38377561, [(337, 1, 2), (73, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨38993281, [(883, 1, 2), (2, 7, 7)]⟩
  (.node ⟨38737273, [(7951, 1, 2)]⟩
  (.node ⟨38535421, [(439, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨38797181, [(229, 1, 2), (197, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨39112973, [(9887, 1, 2)]⟩
  (.node ⟨39057773, [(17, 2, 2), (113, 1, 3)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨40942201, [(181, 1, 2), (29, 1, 2), (5, 2, 5)]⟩
  (.node ⟨40694993, [(2017, 1, 2), (97, 1, 2)]⟩
  (.node ⟨39970741, [(263, 1, 2), (149, 1, 2)]⟩
  (.node ⟨39546977, [(176549, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨40221481, [(59, 1, 2), (23, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨40869841, [(137, 1, 2), (113, 1, 2)]⟩
  (.node ⟨40711133, [(1009, 1, 2), (131, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨41770457, [(317, 1, 2), (181, 1, 2)]⟩
  (.node ⟨41337841, [(4201, 1, 2), (41, 1, 2)]⟩
  (.node ⟨41070301, [(8053, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨41486941, [(911, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨42293089, [(131, 1, 2), (59, 1, 2)]⟩
  (.node ⟨41870401, [(2, 6, 7), (61, 1, 2), (5, 2, 3)]⟩
  .empty
  .empty)
  .empty)))))

def primes86 : Table := .node ⟨42698041, [(4621, 1, 2), (11, 1, 2)]⟩ primes87 primes88

def primes85 : Table :=
  (.node ⟨26801633, [(5857, 1, 2)]⟩
  (.node ⟨24985381, [(101, 1, 2), (31, 1, 2), (19, 1, 2)]⟩
  (.node ⟨23752777, [(239, 1, 2), (101, 1, 2)]⟩
  (.node ⟨23521313, [(181, 1, 2), (131, 1, 2)]⟩
  (.node ⟨23421217, [(383, 1, 2), (7, 2, 2)]⟩
  (.node ⟨23399641, [(311, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨23469181, [(173, 1, 2), (19, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨23660809, [(985867, 1, 2)]⟩
  (.node ⟨23605321, [(859, 1, 2), (229, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨24345749, [(124213, 1, 2)]⟩
  (.node ⟨23899493, [(314467, 1, 2)]⟩
  (.node ⟨23798101, [(3449, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨24297421, [(83, 1, 2), (41, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨24920369, [(8329, 1, 2)]⟩
  (.node ⟨24852721, [(103553, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨25948387, [(11351, 1, 2)]⟩
  (.node ⟨25654169, [(2207, 1, 2), (1453, 1, 2)]⟩
  (.node ⟨25266737, [(421, 1, 2), (11, 2, 2)]⟩
  (.node ⟨25121441, [(797, 1, 2), (197, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨25625641, [(1193, 1, 2), (179, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨25819489, [(2423, 1, 2), (37, 1, 2)]⟩
  (.node ⟨25766017, [(3947, 1, 2), (2, 7, 5)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨26619713, [(59419, 1, 2)]⟩
  (.node ⟨26425211, [(271, 1, 2), (199, 1, 2)]⟩
  (.node ⟨25999261, [(601, 1, 2), (103, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨26538929, [(127591, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨26742977, [(32143, 1, 2)]⟩
  (.node ⟨26739677, [(24851, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨29619497, [(52147, 1, 2)]⟩
  (.node ⟨28121017, [(15217, 1, 2)]⟩
  (.node ⟨27192041, [(967, 1, 2), (37, 1, 2)]⟩
  (.node ⟨27027181, [(150151, 1, 2)]⟩
  (.node ⟨26951789, [(821, 1, 2), (283, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨27040121, [(199, 1, 2), (79, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨28042561, [(107, 1, 2), (2, 6, 11)]⟩
  (.node ⟨27758701, [(149, 1, 2), (3, 4, 5)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨28796461, [(271, 1, 2), (23, 1, 2)]⟩
  (.node ⟨28569241, [(3779, 1, 2), (3, 3, 2)]⟩
  (.node ⟨28433341, [(419, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨28681381, [(103, 1, 2), (17, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨29498881, [(2, 9, 7), (167, 1, 2)]⟩
  (.node ⟨29058137, [(3632267, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨31242049, [(181, 1, 2), (2, 6, 7)]⟩
  (.node ⟨30494881, [(181, 1, 2), (3, 4, 2)]⟩
  (.node ⟨29961541, [(79, 1, 2), (7, 2, 2), (43, 1, 2)]⟩
  (.node ⟨29872279, [(1659571, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨30101041, [(431, 1, 2), (97, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨30646621, [(103, 1, 2), (29, 1, 2), (3, 3, 2)]⟩
  (.node ⟨30561991, [(1018733, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨31780193, [(1783, 1, 2), (557, 1, 2)]⟩
  (.node ⟨31454201, [(157271, 1, 2)]⟩
  (.node ⟨31436129, [(57787, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨31623509, [(8893, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨32042753, [(17881, 1, 2)]⟩
  (.node ⟨31916851, [(269, 1, 2), (113, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes84 : Table :=
  (.node ⟨19496537, [(6983, 1, 2)]⟩
  (.node ⟨18287153, [(6763, 1, 2)]⟩
  (.node ⟨17734033, [(41051, 1, 2)]⟩
  (.node ⟨17537857, [(13049, 1, 2)]⟩
  (.node ⟨17281321, [(2939, 1, 2), (7, 2, 2)]⟩
  (.node ⟨17117101, [(5, 2, 2), (19, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨17516857, [(821, 1, 2), (127, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨17653733, [(18313, 1, 2)]⟩
  (.node ⟨17649217, [(2357, 1, 2), (2, 6, 5)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨17907121, [(19, 1, 2), (17, 1, 2), (2, 4, 13)]⟩
  (.node ⟨17867669, [(257, 1, 2), (191, 1, 2)]⟩
  (.node ⟨17844721, [(74353, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨17877289, [(5209, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨18174421, [(137, 1, 2), (67, 1, 2)]⟩
  (.node ⟨18012193, [(461, 1, 2), (37, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨19006409, [(139753, 1, 2)]⟩
  (.node ⟨18693601, [(7789, 1, 2)]⟩
  (.node ⟨18610913, [(257, 1, 2), (73, 1, 2)]⟩
  (.node ⟨18484889, [(4271, 1, 2), (541, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨18611101, [(113, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨19005241, [(1453, 1, 2), (109, 1, 2)]⟩
  (.node ⟨18994169, [(139663, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨19267711, [(439, 1, 2), (19, 1, 2)]⟩
  (.node ⟨19213801, [(1033, 1, 2), (31, 1, 2)]⟩
  (.node ⟨19188781, [(337, 1, 2), (73, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨19246013, [(3469, 1, 2), (73, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨19368637, [(7951, 1, 2)]⟩
  (.node ⟨19350421, [(311, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨21693361, [(409, 1, 2), (17, 1, 2)]⟩
  (.node ⟨20028121, [(211, 1, 2), (113, 1, 2)]⟩
  (.node ⟨19815487, [(17291, 1, 2)]⟩
  (.node ⟨19545481, [(54293, 1, 2)]⟩
  (.node ⟨19505701, [(21673, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨19761697, [(1163, 1, 2), (59, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨19997521, [(859, 1, 2), (97, 1, 2)]⟩
  (.node ⟨19851301, [(137, 1, 2), (5, 2, 5), (23, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨21115837, [(53, 1, 2), (31, 1, 2), (3, 3, 2)]⟩
  (.node ⟨20231161, [(3181, 1, 2), (53, 1, 2)]⟩
  (.node ⟨20218441, [(17, 2, 2), (53, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨20571977, [(2571497, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨21654781, [(1097, 1, 2), (47, 1, 2)]⟩
  (.node ⟨21580813, [(54497, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨22361593, [(1193, 1, 2), (71, 1, 3)]⟩
  (.node ⟨21853709, [(7393, 1, 2)]⟩
  (.node ⟨21728297, [(17987, 1, 2)]⟩
  (.node ⟨21720233, [(6449, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨21765101, [(59, 1, 2), (31, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨22105931, [(1511, 1, 2), (19, 1, 2)]⟩
  (.node ⟨21905581, [(1103, 1, 2), (331, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨23211889, [(139, 1, 2), (71, 1, 2)]⟩
  (.node ⟨23189041, [(107, 1, 2), (43, 1, 2), (2, 4, 11)]⟩
  (.node ⟨22627217, [(61487, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨23204429, [(1523, 1, 2), (293, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨23317621, [(683, 1, 2), (569, 1, 2)]⟩
  (.node ⟨23277833, [(70969, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes83 : Table := .node ⟨23393179, [(433207, 1, 2)]⟩ primes84 primes85

def primes82 : Table := .node ⟨32072041, [(89, 1, 2), (13, 1, 2), (11, 1, 2)]⟩ primes83 primes86

def primes81 : Table := .node ⟨56934571, [(503, 1, 2), (7, 3, 2)]⟩ primes82 primes89

def primes80 : Table :=
  (.node ⟨14398231, [(271, 1, 2), (23, 1, 2)]⟩
  (.node ⟨13532669, [(2909, 1, 2), (1163, 1, 2)]⟩
  (.node ⟨12614113, [(6257, 1, 2)]⟩
  (.node ⟨12545041, [(313, 1, 2), (167, 1, 2)]⟩
  (.node ⟨12492691, [(101, 1, 2), (31, 1, 2), (19, 1, 2)]⟩
  (.node ⟨12409801, [(43, 1, 2), (37, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨12495001, [(5, 4, 3), (7, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨12605221, [(251, 1, 2), (3, 4, 2)]⟩
  (.node ⟨12552233, [(71, 1, 3), (7, 2, 2), (41, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨12739637, [(1129, 1, 2), (31, 1, 2)]⟩
  (.node ⟨12716887, [(23291, 1, 2)]⟩
  (.node ⟨12641371, [(3541, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨12728509, [(587, 1, 2), (139, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨13231901, [(523, 1, 2), (5, 2, 2)]⟩
  (.node ⟨13076797, [(709, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨14060509, [(15217, 1, 2)]⟩
  (.node ⟨14021281, [(107, 1, 2), (2, 5, 11), (13, 1, 2)]⟩
  (.node ⟨13933921, [(2, 5, 17), (29, 1, 2), (13, 1, 2)]⟩
  (.node ⟨13929961, [(173, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨13944481, [(139, 1, 2), (2, 5, 7)]⟩
  .empty
  .empty))
  (.node ⟨14053393, [(32531, 1, 2)]⟩
  (.node ⟨14023649, [(4339, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨14233643, [(7547, 1, 2)]⟩
  (.node ⟨14076001, [(5, 3, 2), (2, 5, 19)]⟩
  (.node ⟨14069057, [(219829, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨14157677, [(272263, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨14353441, [(1759, 1, 3), (2, 5, 13)]⟩
  (.node ⟨14303281, [(977, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨15050521, [(431, 1, 2), (97, 1, 2)]⟩
  (.node ⟨14703127, [(12697, 1, 2)]⟩
  (.node ⟨14574601, [(2699, 1, 2), (3, 3, 2)]⟩
  (.node ⟨14488937, [(547, 1, 2), (43, 1, 2)]⟩
  (.node ⟨14448877, [(4027, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨14557393, [(2351, 1, 2), (43, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨14689561, [(751, 1, 2), (163, 1, 2)]⟩
  (.node ⟨14651557, [(32999, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨14873017, [(1327, 1, 2), (467, 1, 2)]⟩
  (.node ⟨14802241, [(907, 1, 2), (2, 6, 7)]⟩
  (.node ⟨14747881, [(181, 1, 2), (97, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨14808097, [(197, 1, 2), (3, 4, 2)]⟩
  .empty
  .empty))
  (.node ⟨14965921, [(547, 1, 2), (2, 5, 7)]⟩
  (.node ⟨14877857, [(3907, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨16068781, [(109, 1, 2), (3, 4, 3)]⟩
  (.node ⟨15629641, [(233, 1, 2), (43, 1, 3)]⟩
  (.node ⟨15323311, [(103, 1, 2), (29, 1, 2), (3, 3, 2)]⟩
  (.node ⟨15295981, [(461, 1, 2), (79, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨15617501, [(6247, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨16009841, [(113, 1, 2), (23, 1, 2), (2, 4, 3)]⟩
  (.node ⟨15966901, [(157, 1, 2), (113, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨16546793, [(2068349, 1, 2)]⟩
  (.node ⟨16394509, [(11677, 1, 2)]⟩
  (.node ⟨16307761, [(571, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  .empty)
  (.node ⟨17046961, [(139, 1, 2), (73, 1, 2)]⟩
  (.node ⟨17014873, [(101279, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes79 : Table :=
  (.node ⟨10815901, [(1163, 1, 2), (31, 1, 2)]⟩
  (.node ⟨9929089, [(13, 2, 2), (2, 7, 19)]⟩
  (.node ⟨9576439, [(1171, 1, 2), (47, 1, 2)]⟩
  (.node ⟨9383281, [(39097, 1, 2)]⟩
  (.node ⟨9197761, [(67, 1, 2), (2, 6, 7)]⟩
  (.node ⟨9143633, [(571477, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨9305551, [(113, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨9569969, [(598123, 1, 2)]⟩
  (.node ⟨9456901, [(1087, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨9684629, [(142421, 1, 2)]⟩
  (.node ⟨9594391, [(337, 1, 2), (73, 1, 2)]⟩
  (.node ⟨9586069, [(353, 1, 2), (73, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨9606901, [(1033, 1, 2), (31, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨9853169, [(373, 1, 2), (127, 1, 2)]⟩
  (.node ⟨9846593, [(709, 1, 2), (2, 6, 3)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨10424857, [(33413, 1, 2)]⟩
  (.node ⟨10401361, [(2281, 1, 2), (19, 1, 2)]⟩
  (.node ⟨10179569, [(937, 1, 2), (97, 1, 2)]⟩
  (.node ⟨9985057, [(2213, 1, 2), (47, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨10294337, [(12373, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨10414577, [(650911, 1, 2)]⟩
  (.node ⟨10411127, [(24907, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨10735849, [(2161, 1, 2), (3, 3, 3)]⟩
  (.node ⟨10476929, [(1063, 1, 2), (2, 7, 3)]⟩
  (.node ⟨10435409, [(34327, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨10503001, [(389, 1, 2), (5, 3, 2)]⟩
  .empty
  .empty))
  (.node ⟨10760161, [(773, 1, 2), (2, 5, 7)]⟩
  (.node ⟨10753313, [(336041, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨11515201, [(2399, 1, 2), (2, 6, 7)]⟩
  (.node ⟨11090353, [(2539, 1, 2), (2, 4, 5)]⟩
  (.node ⟨10977289, [(19, 2, 2), (181, 1, 2)]⟩
  (.node ⟨10947437, [(5233, 1, 2)]⟩
  (.node ⟨10932881, [(2789, 1, 2), (7, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨10964017, [(149, 1, 2), (73, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨11012317, [(4229, 1, 2)]⟩
  (.node ⟨11002741, [(67, 1, 2), (23, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨11338373, [(6733, 1, 2)]⟩
  (.node ⟨11297057, [(6661, 1, 2)]⟩
  (.node ⟨11143921, [(787, 1, 2), (59, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨11324041, [(61, 1, 2), (17, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨11412353, [(271, 1, 2), (2, 7, 3)]⟩
  (.node ⟨11382353, [(711397, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨11899051, [(3449, 1, 2), (5, 2, 2)]⟩
  (.node ⟨11701577, [(619, 1, 2), (139, 1, 2)]⟩
  (.node ⟨11594521, [(107, 1, 2), (43, 1, 2)]⟩
  (.node ⟨11524801, [(7, 4, 2), (2, 6, 11)]⟩
  .empty
  .empty)
  (.node ⟨11678311, [(167, 1, 2), (37, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨11863321, [(487, 1, 2), (29, 1, 2)]⟩
  (.node ⟨11795681, [(107, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨12148711, [(83, 1, 2), (41, 1, 2), (17, 1, 2)]⟩
  (.node ⟨11961797, [(547, 1, 2), (71, 1, 2)]⟩
  (.node ⟨11914033, [(313, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨11987203, [(1997867, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨12229073, [(764317, 1, 2)]⟩
  (.node ⟨12167569, [(12071, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes78 : Table := .node ⟨12358769, [(5557, 1, 2)]⟩ primes79 primes80

def primes77 : Table :=
  (.node ⟨7482961, [(547, 1, 2), (19, 1, 2)]⟩
  (.node ⟨6865361, [(85817, 1, 2)]⟩
  (.node ⟨6485081, [(53, 1, 2), (23, 1, 2), (19, 1, 2)]⟩
  (.node ⟨6347611, [(70529, 1, 2)]⟩
  (.node ⟨6226921, [(353, 1, 2), (7, 2, 3)]⟩
  (.node ⟨6190259, [(1993, 1, 2), (1553, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨6262261, [(61, 1, 3), (59, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨6402953, [(9643, 1, 2)]⟩
  (.node ⟨6376021, [(47, 1, 2), (19, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨6637601, [(8297, 1, 2)]⟩
  (.node ⟨6598313, [(239, 1, 2), (29, 1, 2)]⟩
  (.node ⟨6531319, [(362851, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨6610249, [(101, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨6848701, [(617, 1, 2), (37, 1, 2)]⟩
  (.node ⟨6811741, [(71, 1, 2), (41, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨7208351, [(144167, 1, 2)]⟩
  (.node ⟨6977261, [(2089, 1, 2), (167, 1, 2)]⟩
  (.node ⟨6951563, [(3475781, 1, 2)]⟩
  (.node ⟨6878341, [(103, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨6966961, [(29, 1, 2), (2, 4, 19), (13, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨7131017, [(891377, 1, 2)]⟩
  (.node ⟨7038001, [(5, 3, 5), (23, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨7325779, [(32999, 1, 2)]⟩
  (.node ⟨7282577, [(1327, 1, 2), (7, 3, 2)]⟩
  (.node ⟨7249573, [(18307, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨7320437, [(1621, 1, 2), (1129, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨7436509, [(1327, 1, 2), (467, 1, 2)]⟩
  (.node ⟨7415101, [(107, 1, 2), (5, 2, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨8274401, [(10343, 1, 2)]⟩
  (.node ⟨7904657, [(494041, 1, 2)]⟩
  (.node ⟨7679281, [(653, 1, 2), (7, 2, 2)]⟩
  (.node ⟨7633517, [(397, 1, 2), (23, 1, 2)]⟩
  (.node ⟨7525261, [(431, 1, 2), (97, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨7652273, [(3491, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨7806289, [(3319, 1, 2)]⟩
  (.node ⟨7784221, [(129737, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨8136433, [(56503, 1, 2)]⟩
  (.node ⟨7956061, [(997, 1, 2), (19, 1, 2)]⟩
  (.node ⟨7948643, [(305717, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨8084221, [(2011, 1, 2), (67, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨8243353, [(8807, 1, 2)]⟩
  (.node ⟨8197201, [(3, 4, 3), (5, 2, 2), (23, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨8558551, [(5, 2, 2), (19, 1, 2), (13, 1, 2)]⟩
  (.node ⟨8400901, [(683, 1, 2), (41, 1, 2)]⟩
  (.node ⟨8319121, [(2039, 1, 2), (17, 1, 2)]⟩
  (.node ⟨8274793, [(619, 1, 2), (557, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨8325433, [(115631, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨8464033, [(29389, 1, 2)]⟩
  (.node ⟨8455121, [(6217, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨8949113, [(2297, 1, 2), (487, 1, 2)]⟩
  (.node ⟨8824201, [(191, 1, 2), (5, 2, 2)]⟩
  (.node ⟨8572117, [(131, 1, 2), (41, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨8941147, [(1747, 1, 2), (853, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨8993041, [(101, 1, 2), (53, 1, 2)]⟩
  (.node ⟨8950681, [(23, 2, 2), (47, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes76 : Table :=
  (.node ⟨5035777, [(2, 8, 5), (83, 1, 2)]⟩
  (.node ⟨4736653, [(394721, 1, 2)]⟩
  (.node ⟨4480013, [(6257, 1, 2)]⟩
  (.node ⟨4388413, [(587, 1, 2), (89, 1, 2)]⟩
  (.node ⟨4311569, [(269473, 1, 2)]⟩
  (.node ⟨4292161, [(263, 1, 2), (2, 6, 7)]⟩
  .empty
  .empty)
  (.node ⟨4350889, [(20143, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4453937, [(29, 2, 2), (331, 1, 2)]⟩
  (.node ⟨4452893, [(1669, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨4590877, [(2003, 1, 2), (191, 1, 2)]⟩
  (.node ⟨4503001, [(5, 3, 2), (79, 1, 2)]⟩
  (.node ⟨4501733, [(1125433, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨4519817, [(1877, 1, 2), (43, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4697081, [(117427, 1, 2)]⟩
  (.node ⟨4648201, [(127, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨4842577, [(33629, 1, 2)]⟩
  (.node ⟨4827737, [(603467, 1, 2)]⟩
  (.node ⟨4800661, [(89, 1, 2), (31, 1, 2)]⟩
  (.node ⟨4769873, [(1237, 1, 2), (241, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨4824529, [(100511, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4837633, [(6299, 1, 2)]⟩
  (.node ⟨4832941, [(311, 1, 2), (37, 1, 3)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨4899329, [(1367, 1, 2), (2, 9, 3)]⟩
  (.node ⟨4871569, [(211, 1, 2), (37, 1, 2)]⟩
  (.node ⟨4864081, [(1559, 1, 2), (2, 4, 7)]⟩
  .empty
  .empty)
  (.node ⟨4880839, [(947, 1, 2), (859, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4925573, [(18379, 1, 2)]⟩
  (.node ⟨4904233, [(1609, 1, 2), (127, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨5571961, [(787, 1, 2), (59, 1, 2)]⟩
  (.node ⟨5389361, [(101, 1, 2), (29, 1, 2)]⟩
  (.node ⟨5229569, [(5107, 1, 2)]⟩
  (.node ⟨5194883, [(79, 1, 2), (61, 1, 2)]⟩
  (.node ⟨5091241, [(29, 1, 2), (19, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨5200681, [(2281, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨5361361, [(251, 1, 2), (89, 1, 2)]⟩
  (.node ⟨5297209, [(31531, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨5541121, [(2, 8, 7), (37, 1, 2)]⟩
  (.node ⟨5501189, [(337, 1, 2), (53, 1, 2)]⟩
  (.node ⟨5412481, [(2819, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨5501371, [(67, 1, 2), (23, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨5560279, [(139, 1, 2), (113, 1, 2)]⟩
  (.node ⟨5548217, [(693527, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨5931661, [(487, 1, 2), (29, 1, 2)]⟩
  (.node ⟨5798257, [(1069, 1, 2), (113, 1, 2)]⟩
  (.node ⟨5732141, [(9883, 1, 2)]⟩
  (.node ⟨5639857, [(117497, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨5749441, [(113, 1, 2), (2, 6, 7)]⟩
  .empty
  .empty))
  (.node ⟨5892113, [(6037, 1, 2)]⟩
  (.node ⟨5878799, [(2939399, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨6121501, [(5, 3, 2), (53, 1, 2)]⟩
  (.node ⟨6093541, [(349, 1, 2), (97, 1, 2)]⟩
  (.node ⟨6040663, [(7243, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨6119933, [(43, 1, 2), (23, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨6165017, [(317, 1, 2), (17, 1, 2)]⟩
  (.node ⟨6128113, [(127669, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes75 : Table := .node ⟨6181057, [(73, 1, 2), (2, 6, 5)]⟩ primes76 primes77

def primes74 : Table := .node ⟨9092723, [(267433, 1, 2)]⟩ primes75 primes78

def primes73 : Table :=
  (.node ⟨3597017, [(173, 1, 2), (113, 1, 2)]⟩
  (.node ⟨3355241, [(521, 1, 2), (23, 1, 2)]⟩
  (.node ⟨3113633, [(97301, 1, 2)]⟩
  (.node ⟨3025793, [(307, 1, 2), (2, 7, 3)]⟩
  (.node ⟨3023341, [(1229, 1, 2), (41, 1, 2)]⟩
  (.node ⟨2990677, [(1009, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3024083, [(1512041, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3079441, [(47, 1, 2), (2, 4, 11), (13, 1, 2)]⟩
  (.node ⟨3070289, [(509, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨3229649, [(2843, 1, 2)]⟩
  (.node ⟨3213377, [(2, 6, 3), (59, 1, 2)]⟩
  (.node ⟨3123173, [(3533, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3223261, [(127, 1, 2), (47, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3268207, [(5857, 1, 2)]⟩
  (.node ⟨3248701, [(7, 2, 2), (5, 2, 5), (17, 1, 3)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨3445529, [(430691, 1, 2)]⟩
  (.node ⟨3425447, [(6367, 1, 2)]⟩
  (.node ⟨3365633, [(13147, 1, 2)]⟩
  (.node ⟨3356641, [(3, 4, 2), (37, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3403441, [(163, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3436481, [(10739, 1, 2)]⟩
  (.node ⟨3427513, [(12983, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨3512233, [(48781, 1, 2)]⟩
  (.node ⟨3475781, [(61, 1, 2), (37, 1, 2)]⟩
  (.node ⟨3451793, [(215737, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3483481, [(29, 1, 2), (13, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3567121, [(167, 1, 2), (89, 1, 2)]⟩
  (.node ⟨3535141, [(443, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨3795457, [(2, 9, 5), (353, 1, 2)]⟩
  (.node ⟨3729181, [(683, 1, 2), (13, 1, 2)]⟩
  (.node ⟨3696481, [(151, 1, 3), (2, 5, 7)]⟩
  (.node ⟨3669709, [(79, 2, 2)]⟩
  (.node ⟨3632267, [(165103, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3674761, [(271, 1, 2), (113, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3723721, [(31, 1, 2), (13, 1, 2), (11, 1, 2)]⟩
  (.node ⟨3706193, [(33091, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨3762631, [(431, 1, 2), (97, 1, 2)]⟩
  (.node ⟨3743737, [(401, 1, 2), (389, 1, 2)]⟩
  (.node ⟨3732221, [(1031, 1, 2), (181, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3751421, [(1753, 1, 2), (107, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3766417, [(78467, 1, 2)]⟩
  (.node ⟨3763483, [(33013, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨3978031, [(997, 1, 2), (19, 1, 2)]⟩
  (.node ⟨3898001, [(1949, 1, 2), (5, 3, 2)]⟩
  (.node ⟨3851041, [(113, 1, 2), (71, 1, 2)]⟩
  (.node ⟨3802093, [(45263, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3889261, [(41, 1, 2), (31, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3973381, [(1409, 1, 2), (47, 1, 2)]⟩
  (.node ⟨3930841, [(179, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨4124801, [(1289, 1, 2), (2, 7, 3)]⟩
  (.node ⟨4061137, [(73, 1, 2), (61, 1, 2)]⟩
  (.node ⟨4042111, [(2011, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨4086457, [(673, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4200451, [(683, 1, 2), (41, 1, 2)]⟩
  (.node ⟨4171231, [(2207, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes72 : Table :=
  (.node ⟨2607989, [(651997, 1, 2)]⟩
  (.node ⟨2432041, [(1559, 1, 2), (13, 1, 2)]⟩
  (.node ⟨2355233, [(6691, 1, 2)]⟩
  (.node ⟨2318153, [(151, 1, 2), (101, 1, 2)]⟩
  (.node ⟨2273603, [(36671, 1, 2)]⟩
  (.node ⟨2271337, [(293, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2274017, [(397, 1, 2), (179, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2349209, [(293651, 1, 2)]⟩
  (.node ⟨2334961, [(47, 1, 2), (3, 3, 2), (23, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2381957, [(929, 1, 2), (641, 1, 2)]⟩
  (.node ⟨2366209, [(2, 8, 7), (79, 1, 2)]⟩
  (.node ⟨2358617, [(22679, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2371819, [(395303, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2423789, [(605947, 1, 2)]⟩
  (.node ⟨2420849, [(151303, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨2521817, [(28657, 1, 2)]⟩
  (.node ⟨2488709, [(622177, 1, 2)]⟩
  (.node ⟨2472209, [(149, 1, 2), (61, 1, 2)]⟩
  (.node ⟨2436257, [(4007, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2483561, [(2141, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2506561, [(373, 1, 2), (2, 6, 11)]⟩
  (.node ⟨2491729, [(61, 1, 2), (37, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2592241, [(1543, 1, 2), (2, 4, 13)]⟩
  (.node ⟨2571497, [(2531, 1, 2)]⟩
  (.node ⟨2552833, [(2, 10, 5), (277, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2574181, [(227, 1, 2), (3, 4, 2)]⟩
  .empty
  .empty))
  (.node ⟨2601481, [(163, 1, 2), (19, 1, 2)]⟩
  (.node ⟨2600341, [(2281, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨2773633, [(233, 1, 2), (2, 7, 5)]⟩
  (.node ⟨2687953, [(1931, 1, 2)]⟩
  (.node ⟨2680681, [(251, 1, 2), (89, 1, 2)]⟩
  (.node ⟨2639353, [(6469, 1, 2)]⟩
  (.node ⟨2635949, [(2003, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2662399, [(701, 1, 2), (211, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2681729, [(2, 7, 3), (73, 1, 2)]⟩
  (.node ⟨2680753, [(55849, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2735809, [(14249, 1, 2)]⟩
  (.node ⟨2709841, [(1613, 1, 2), (2, 4, 11)]⟩
  (.node ⟨2706241, [(2819, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2723789, [(1307, 1, 2), (521, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2763601, [(7, 2, 2), (47, 1, 2)]⟩
  (.node ⟨2740141, [(1171, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨2878873, [(119953, 1, 2)]⟩
  (.node ⟨2841109, [(733, 1, 2), (19, 1, 2)]⟩
  (.node ⟨2788529, [(439, 1, 2), (397, 1, 2)]⟩
  (.node ⟨2776817, [(24793, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2834581, [(397, 1, 2), (17, 1, 3)]⟩
  .empty
  .empty))
  (.node ⟨2874721, [(113, 1, 2), (53, 1, 2)]⟩
  (.node ⟨2853661, [(239, 1, 2), (199, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2895449, [(443, 1, 2), (43, 1, 2)]⟩
  (.node ⟨2884493, [(251, 1, 2), (13, 2, 2)]⟩
  (.node ⟨2879713, [(101, 1, 2), (3, 4, 2)]⟩
  .empty
  .empty)
  (.node ⟨2889841, [(12041, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2939399, [(19087, 1, 2)]⟩
  (.node ⟨2902609, [(6719, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes71 : Table := .node ⟨2949953, [(46093, 1, 2)]⟩ primes72 primes73

def primes70 : Table :=
  (.node ⟨1864591, [(683, 1, 2), (13, 1, 2)]⟩
  (.node ⟨1756793, [(219599, 1, 2)]⟩
  (.node ⟨1724689, [(59, 1, 2), (29, 1, 2)]⟩
  (.node ⟨1713769, [(101, 2, 2)]⟩
  (.node ⟨1678321, [(3, 4, 5), (37, 1, 2)]⟩
  (.node ⟨1659571, [(107, 1, 2), (47, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1698913, [(347, 1, 2), (2, 5, 5)]⟩
  .empty
  .empty))
  (.node ⟨1723769, [(215471, 1, 2)]⟩
  (.node ⟨1718593, [(8951, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1741741, [(29, 1, 2), (13, 1, 2), (11, 1, 2)]⟩
  (.node ⟨1736797, [(1433, 1, 2)]⟩
  (.node ⟨1724741, [(1039, 1, 2), (83, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1738273, [(953, 1, 2), (2, 5, 5)]⟩
  .empty
  .empty))
  (.node ⟨1744733, [(2087, 1, 2)]⟩
  (.node ⟨1744273, [(12113, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨1814737, [(491, 1, 2), (2, 4, 5)]⟩
  (.node ⟨1782961, [(23, 1, 2), (19, 1, 2), (17, 1, 2)]⟩
  (.node ⟨1768537, [(11, 2, 2), (29, 1, 2)]⟩
  (.node ⟨1757417, [(219677, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1769777, [(2087, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1802513, [(112657, 1, 2)]⟩
  (.node ⟨1789993, [(8287, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1840723, [(23599, 1, 2)]⟩
  (.node ⟨1818521, [(4133, 1, 2)]⟩
  (.node ⟨1816007, [(908003, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1818979, [(269, 1, 2), (7, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨1861861, [(31, 1, 2), (13, 1, 2), (11, 1, 2)]⟩
  (.node ⟨1848241, [(151, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨2055953, [(6763, 1, 2)]⟩
  (.node ⟨1972777, [(6323, 1, 2)]⟩
  (.node ⟨1946641, [(8111, 1, 2)]⟩
  (.node ⟨1897729, [(353, 1, 2), (2, 8, 13)]⟩
  (.node ⟨1870951, [(12473, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1939801, [(61, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1961929, [(293, 1, 2), (31, 1, 2)]⟩
  (.node ⟨1954769, [(122173, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2012033, [(1429, 1, 2)]⟩
  (.node ⟨1997867, [(1787, 1, 2)]⟩
  (.node ⟨1977581, [(101, 1, 2), (89, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2003201, [(313, 1, 2), (2, 8, 3)]⟩
  .empty
  .empty))
  (.node ⟨2045753, [(113, 1, 2), (73, 1, 2)]⟩
  (.node ⟨2031937, [(557, 1, 2), (2, 6, 5)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨2119913, [(1373, 1, 2), (193, 1, 2)]⟩
  (.node ⟨2098897, [(599, 1, 2), (73, 1, 2)]⟩
  (.node ⟨2075257, [(41, 1, 2), (37, 1, 2)]⟩
  (.node ⟨2068349, [(517087, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2098609, [(43721, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2117561, [(317, 1, 2), (167, 1, 2)]⟩
  (.node ⟨2116129, [(67, 1, 2), (47, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2221069, [(185089, 1, 2)]⟩
  (.node ⟨2150719, [(31, 2, 2), (373, 1, 2)]⟩
  (.node ⟨2141917, [(593, 1, 2), (43, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2198617, [(569, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2256259, [(12967, 1, 2)]⟩
  (.node ⟨2254297, [(8539, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes69 : Table :=
  (.node ⟨1306519, [(12809, 1, 2)]⟩
  (.node ⟨1196813, [(691, 1, 2), (433, 1, 2)]⟩
  (.node ⟨1127969, [(349, 1, 2), (101, 1, 2)]⟩
  (.node ⟨1097081, [(27427, 1, 2)]⟩
  (.node ⟨1092961, [(2, 5, 17), (3, 3, 2), (23, 1, 2)]⟩
  (.node ⟨1090721, [(401, 1, 2), (2, 5, 3)]⟩
  .empty
  .empty)
  (.node ⟨1095569, [(68473, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1127149, [(8539, 1, 2)]⟩
  (.node ⟨1125433, [(7, 2, 3), (29, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1180877, [(295219, 1, 2)]⟩
  (.node ⟨1141027, [(10009, 1, 2)]⟩
  (.node ⟨1128811, [(197, 1, 2), (191, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1143113, [(3323, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1196281, [(3323, 1, 2)]⟩
  (.node ⟨1187489, [(863, 1, 2), (43, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨1256009, [(929, 1, 2), (13, 2, 2)]⟩
  (.node ⟨1222633, [(16981, 1, 2)]⟩
  (.node ⟨1207429, [(421, 1, 2), (239, 1, 2)]⟩
  (.node ⟨1203421, [(647, 1, 2), (31, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1216021, [(1559, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1243393, [(1619, 1, 2)]⟩
  (.node ⟨1236857, [(443, 1, 2), (349, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1286657, [(2, 9, 3), (359, 1, 2)]⟩
  (.node ⟨1257953, [(2069, 1, 2)]⟩
  (.node ⟨1256737, [(53, 1, 2), (2, 5, 5)]⟩
  .empty
  .empty)
  (.node ⟨1265519, [(1321, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1294609, [(3853, 1, 2)]⟩
  (.node ⟨1288993, [(463, 1, 2), (2, 5, 5)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨1512041, [(367, 1, 2), (103, 1, 2)]⟩
  (.node ⟨1421317, [(3037, 1, 2)]⟩
  (.node ⟨1359937, [(787, 1, 2), (2, 6, 5)]⟩
  (.node ⟨1355329, [(181, 1, 2), (2, 6, 7)]⟩
  (.node ⟨1323689, [(9733, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1357561, [(419, 1, 2), (3, 4, 3)]⟩
  .empty
  .empty))
  (.node ⟨1414697, [(977, 1, 2), (181, 1, 2)]⟩
  (.node ⟨1389697, [(2, 7, 5), (47, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1481189, [(1049, 1, 2), (353, 1, 2)]⟩
  (.node ⟨1464817, [(30517, 1, 2)]⟩
  (.node ⟨1439369, [(25703, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1466449, [(223, 1, 2), (137, 1, 3)]⟩
  .empty
  .empty))
  (.node ⟨1500823, [(27793, 1, 2)]⟩
  (.node ⟨1487359, [(4349, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨1573709, [(991, 1, 2), (397, 1, 2)]⟩
  (.node ⟨1534289, [(103, 1, 2), (7, 2, 2)]⟩
  (.node ⟨1518589, [(109, 1, 2), (3, 4, 3)]⟩
  (.node ⟨1518313, [(1543, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1524377, [(167, 1, 2), (163, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1563137, [(2, 9, 3), (71, 1, 2)]⟩
  (.node ⟨1539721, [(47, 1, 2), (13, 1, 2), (3, 2, 3)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1624351, [(7, 2, 2), (5, 2, 2), (17, 1, 2)]⟩
  (.node ⟨1605761, [(193, 1, 2), (2, 7, 3)]⟩
  (.node ⟨1594897, [(223, 1, 2), (149, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1607513, [(4673, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1632509, [(408127, 1, 2)]⟩
  (.node ⟨1625207, [(2383, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes68 : Table := .node ⟨1637371, [(113, 1, 2), (23, 1, 2)]⟩ primes69 primes70

def primes67 : Table := .node ⟨2256931, [(643, 1, 2), (3, 3, 11)]⟩ primes68 primes71

def primes66 : Table := .node ⟨4232257, [(67, 1, 2), (2, 6, 5)]⟩ primes67 primes74

def primes65 : Table := .node ⟨17105401, [(43, 1, 2), (5, 2, 2), (17, 1, 2)]⟩ primes66 primes81

def primes64 : Table := .node ⟨208211777, [(79349, 1, 2)]⟩ primes65 primes96

def primes63 : Table :=
  (.node ⟨971561, [(227, 1, 2), (107, 1, 2)]⟩
  (.node ⟨896633, [(443, 1, 2), (23, 1, 2)]⟩
  (.node ⟨873049, [(3307, 1, 2)]⟩
  (.node ⟨863561, [(21589, 1, 2)]⟩
  (.node ⟨859297, [(8951, 1, 2)]⟩
  (.node ⟨856733, [(293, 1, 2), (43, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨859669, [(1009, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨870871, [(29, 1, 2), (13, 1, 2), (11, 1, 2)]⟩
  (.node ⟨865889, [(27059, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨891481, [(23, 1, 2), (19, 1, 2), (17, 1, 2)]⟩
  (.node ⟨886969, [(127, 1, 2), (97, 1, 2)]⟩
  (.node ⟨879721, [(7331, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨891377, [(55711, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨894997, [(8287, 1, 2)]⟩
  (.node ⟨894689, [(383, 1, 2), (73, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨927961, [(37, 1, 2), (19, 1, 2), (11, 1, 2)]⟩
  (.node ⟨913853, [(151, 1, 2), (89, 1, 2)]⟩
  (.node ⟨908003, [(4243, 1, 2)]⟩
  (.node ⟨904489, [(223, 1, 2), (13, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨911899, [(433, 1, 2), (3, 4, 2)]⟩
  .empty
  .empty))
  (.node ⟨922897, [(29, 1, 2), (17, 1, 2), (2, 4, 5)]⟩
  (.node ⟨919817, [(4999, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨954133, [(3457, 1, 2)]⟩
  (.node ⟨933649, [(367, 1, 2), (53, 1, 2)]⟩
  (.node ⟨930931, [(31, 1, 2), (13, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨949213, [(47, 1, 2), (3, 3, 2)]⟩
  .empty
  .empty))
  (.node ⟨961633, [(3, 4, 2), (53, 1, 2)]⟩
  (.node ⟨959627, [(479813, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨1025537, [(2003, 1, 2)]⟩
  (.node ⟨996601, [(151, 1, 2), (5, 2, 2)]⟩
  (.node ⟨985867, [(23473, 1, 2)]⟩
  (.node ⟨983329, [(10243, 1, 2)]⟩
  (.node ⟨973321, [(8111, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨984491, [(7573, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨989873, [(4759, 1, 2)]⟩
  (.node ⟨989753, [(123719, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1018673, [(63667, 1, 2)]⟩
  (.node ⟨1002241, [(2, 8, 13), (29, 1, 2)]⟩
  (.node ⟨996857, [(2543, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1007161, [(109, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1022209, [(11, 3, 2)]⟩
  (.node ⟨1018733, [(13, 2, 2), (137, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨1061897, [(1097, 1, 2)]⟩
  (.node ⟨1041961, [(457, 1, 2), (19, 1, 2)]⟩
  (.node ⟨1030297, [(42929, 1, 2)]⟩
  (.node ⟨1027679, [(513839, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1036261, [(101, 1, 2), (3, 3, 2)]⟩
  .empty
  .empty))
  (.node ⟨1055809, [(2, 6, 7), (47, 1, 2)]⟩
  (.node ⟨1054993, [(709, 1, 2), (31, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1069819, [(79, 1, 2), (61, 1, 2)]⟩
  (.node ⟨1068409, [(71, 1, 2), (19, 1, 2)]⟩
  (.node ⟨1065137, [(66571, 1, 2)]⟩
  .empty
  .empty)
  .empty)
  (.node ⟨1071181, [(541, 1, 2), (11, 1, 2)]⟩
  (.node ⟨1071121, [(4463, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes62 : Table :=
  (.node ⟨733813, [(61151, 1, 2)]⟩
  (.node ⟨662287, [(151, 1, 2), (43, 1, 2)]⟩
  (.node ⟨646433, [(20201, 1, 2)]⟩
  (.node ⟨629113, [(2383, 1, 2)]⟩
  (.node ⟨624007, [(34667, 1, 2)]⟩
  (.node ⟨623041, [(2, 6, 7), (59, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨625777, [(13037, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨645137, [(661, 1, 2), (61, 1, 2)]⟩
  (.node ⟨639361, [(2, 7, 11), (37, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨651997, [(6037, 1, 2)]⟩
  (.node ⟨649073, [(359, 1, 2), (113, 1, 2)]⟩
  (.node ⟨647261, [(32363, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨650911, [(1669, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨656119, [(36451, 1, 2)]⟩
  (.node ⟨653929, [(2477, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨693527, [(346763, 1, 2)]⟩
  (.node ⟨688729, [(28697, 1, 2)]⟩
  (.node ⟨675221, [(53, 1, 2), (7, 2, 2)]⟩
  (.node ⟨671753, [(83969, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨679969, [(787, 1, 2), (2, 5, 7)]⟩
  .empty
  .empty))
  (.node ⟨690589, [(19183, 1, 2)]⟩
  (.node ⟨689641, [(821, 1, 2), (2, 3, 11)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨715681, [(71, 1, 2), (2, 5, 11)]⟩
  (.node ⟨704441, [(1601, 1, 2)]⟩
  (.node ⟨703249, [(7, 2, 2), (23, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨711397, [(941, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨728969, [(91121, 1, 2)]⟩
  (.node ⟨724567, [(613, 1, 2), (197, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨785857, [(4093, 1, 2)]⟩
  (.node ⟨742993, [(673, 1, 2), (23, 1, 2)]⟩
  (.node ⟨737999, [(19421, 1, 2)]⟩
  (.node ⟨736037, [(271, 1, 2), (97, 1, 2)]⟩
  (.node ⟨735073, [(2, 5, 5), (31, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨736181, [(36809, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨741137, [(4211, 1, 2)]⟩
  (.node ⟨738797, [(9721, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨764317, [(337, 1, 2), (3, 4, 2)]⟩
  (.node ⟨754073, [(11, 2, 2), (41, 1, 2)]⟩
  (.node ⟨753937, [(139, 1, 2), (113, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨763937, [(23873, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨782921, [(23, 2, 2), (37, 1, 2)]⟩
  (.node ⟨780257, [(659, 1, 2), (37, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨815569, [(1307, 1, 2)]⟩
  (.node ⟨807113, [(433, 1, 2), (233, 1, 2)]⟩
  (.node ⟨791933, [(6827, 1, 2)]⟩
  (.node ⟨788429, [(3719, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨802589, [(709, 1, 2), (283, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨814873, [(1787, 1, 2)]⟩
  (.node ⟨812173, [(1277, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨840601, [(467, 1, 2), (5, 2, 2)]⟩
  (.node ⟨836971, [(1213, 1, 2)]⟩
  (.node ⟨835001, [(5, 4, 2), (167, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨839161, [(3, 4, 3), (37, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨850433, [(2, 9, 3), (151, 1, 2)]⟩
  (.node ⟨845069, [(30181, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes61 : Table := .node ⟨850897, [(311, 1, 2), (19, 1, 2)]⟩ primes62 primes63

def primes60 : Table :=
  (.node ⟨571477, [(47623, 1, 2)]⟩
  (.node ⟨536749, [(44729, 1, 2)]⟩
  (.node ⟨507697, [(1511, 1, 2)]⟩
  (.node ⟨501601, [(2, 5, 23), (5, 2, 2)]⟩
  (.node ⟨500809, [(271, 1, 2), (11, 1, 2)]⟩
  (.node ⟨500177, [(727, 1, 3)]⟩
  .empty
  .empty)
  (.node ⟨501121, [(2, 7, 7), (29, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨505409, [(149, 1, 2), (2, 6, 3)]⟩
  (.node ⟨501617, [(293, 1, 2), (107, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨517087, [(1249, 1, 2)]⟩
  (.node ⟨515149, [(42929, 1, 2)]⟩
  (.node ⟨513839, [(19763, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨515969, [(139, 1, 2), (2, 7, 3)]⟩
  .empty
  .empty))
  (.node ⟨525361, [(199, 1, 2), (2, 4, 13)]⟩
  (.node ⟨520529, [(32533, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨555041, [(3469, 1, 2)]⟩
  (.node ⟨539993, [(67499, 1, 2)]⟩
  (.node ⟨537673, [(521, 1, 2), (43, 1, 2)]⟩
  (.node ⟨536999, [(317, 1, 2), (11, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨537853, [(337, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨553073, [(2659, 1, 2)]⟩
  (.node ⟨540557, [(2017, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨559841, [(3499, 1, 2)]⟩
  (.node ⟨555593, [(1877, 1, 2)]⟩
  (.node ⟨555097, [(229, 1, 2), (101, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨557033, [(7, 4, 2)]⟩
  .empty
  .empty))
  (.node ⟨567121, [(139, 1, 2), (17, 1, 2)]⟩
  (.node ⟨564233, [(70529, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨598141, [(3323, 1, 2)]⟩
  (.node ⟨581597, [(145399, 1, 2)]⟩
  (.node ⟨577817, [(72227, 1, 2)]⟩
  (.node ⟨573473, [(17921, 1, 2)]⟩
  (.node ⟨572069, [(20431, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨576221, [(613, 1, 2), (47, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨581377, [(757, 1, 2), (2, 8, 5)]⟩
  (.node ⟨578597, [(1831, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨590809, [(239, 1, 2), (103, 1, 2)]⟩
  (.node ⟨586801, [(163, 1, 2), (5, 2, 2)]⟩
  (.node ⟨583273, [(8101, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨589481, [(14737, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨598123, [(101, 1, 2), (47, 1, 2)]⟩
  (.node ⟨592049, [(37003, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨615337, [(25639, 1, 2)]⟩
  (.node ⟨605947, [(9181, 1, 2)]⟩
  (.node ⟨603311, [(60331, 1, 2)]⟩
  (.node ⟨603217, [(71, 1, 2), (59, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨603467, [(17749, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨608609, [(2, 5, 3), (19, 1, 2), (13, 1, 2)]⟩
  (.node ⟨608011, [(1559, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨621473, [(19421, 1, 2)]⟩
  (.node ⟨620569, [(13, 2, 2), (3, 3, 2)]⟩
  (.node ⟨620033, [(2, 9, 3), (173, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨620759, [(310379, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨622177, [(6481, 1, 2)]⟩
  (.node ⟨621697, [(1619, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes59 : Table :=
  (.node ⟨432857, [(887, 1, 2)]⟩
  (.node ⟨398339, [(1319, 1, 2)]⟩
  (.node ⟨394721, [(2467, 1, 2)]⟩
  (.node ⟨392929, [(4093, 1, 2)]⟩
  (.node ⟨391801, [(653, 1, 2)]⟩
  (.node ⟨385657, [(16069, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨392177, [(193, 1, 2), (127, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨393697, [(1367, 1, 2)]⟩
  (.node ⟨393577, [(23, 2, 2), (31, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨397297, [(89, 1, 2), (31, 1, 2)]⟩
  (.node ⟨395303, [(197651, 1, 2)]⟩
  (.node ⟨395251, [(5, 3, 2), (31, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨395537, [(419, 1, 2), (59, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨398273, [(127, 1, 2), (2, 6, 3)]⟩
  (.node ⟨397589, [(99397, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨419317, [(421, 1, 2), (83, 1, 2)]⟩
  (.node ⟨414833, [(2357, 1, 2)]⟩
  (.node ⟨407437, [(1787, 1, 2)]⟩
  (.node ⟨403061, [(2879, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨408127, [(271, 1, 2), (251, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨418289, [(2011, 1, 2)]⟩
  (.node ⟨417133, [(11587, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨429413, [(3463, 1, 2)]⟩
  (.node ⟨427457, [(6679, 1, 2)]⟩
  (.node ⟨426193, [(683, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨428161, [(223, 1, 2), (2, 7, 7)]⟩
  .empty
  .empty))
  (.node ⟨431369, [(7703, 1, 2)]⟩
  (.node ⟨430691, [(3313, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨457517, [(4973, 1, 2)]⟩
  (.node ⟨445741, [(23, 1, 2), (19, 1, 3), (17, 1, 2)]⟩
  (.node ⟨437881, [(89, 1, 2), (41, 1, 2)]⟩
  (.node ⟨433513, [(3, 5, 2), (223, 1, 2)]⟩
  (.node ⟨433207, [(587, 1, 2), (41, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨434561, [(2, 7, 3), (97, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨444179, [(31727, 1, 2)]⟩
  (.node ⟨438223, [(73037, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨453421, [(229, 1, 2), (11, 1, 2)]⟩
  (.node ⟨451901, [(4519, 1, 2)]⟩
  (.node ⟨449011, [(1663, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨452377, [(103, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨457057, [(23, 2, 2), (2, 5, 5)]⟩
  (.node ⟨455953, [(59, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨479813, [(119953, 1, 2)]⟩
  (.node ⟨468137, [(359, 1, 2), (163, 1, 2)]⟩
  (.node ⟨460181, [(173, 1, 2), (19, 1, 2)]⟩
  (.node ⟨457609, [(829, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨465781, [(1109, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨478801, [(5, 2, 2), (19, 1, 2), (2, 4, 13)]⟩
  (.node ⟨475621, [(7927, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨487489, [(2539, 1, 2)]⟩
  (.node ⟨480929, [(113, 1, 2), (2, 5, 3)]⟩
  (.node ⟨480209, [(30013, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨487049, [(2647, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨494041, [(179, 1, 2), (23, 1, 2)]⟩
  (.node ⟨488441, [(12211, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes58 : Table := .node ⟨498301, [(151, 1, 2), (5, 2, 2)]⟩ primes59 primes60

def primes57 : Table := .node ⟨622189, [(823, 1, 2)]⟩ primes58 primes61

def primes56 : Table :=
  (.node ⟨336221, [(16811, 1, 2)]⟩
  (.node ⟨315281, [(563, 1, 2)]⟩
  (.node ⟨302273, [(4723, 1, 2)]⟩
  (.node ⟨297169, [(151, 1, 2), (41, 1, 2)]⟩
  (.node ⟨295219, [(71, 1, 2), (3, 3, 3)]⟩
  (.node ⟨294247, [(5449, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨295601, [(739, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨300667, [(50111, 1, 2)]⟩
  (.node ⟨300017, [(1103, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨310379, [(499, 1, 2), (311, 1, 2)]⟩
  (.node ⟨302873, [(17, 2, 3), (131, 1, 2)]⟩
  (.node ⟨302629, [(25219, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨305717, [(3323, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨314467, [(3083, 1, 2)]⟩
  (.node ⟨312701, [(59, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨324073, [(643, 1, 2)]⟩
  (.node ⟨319993, [(199, 1, 2), (67, 1, 2)]⟩
  (.node ⟨318211, [(10607, 1, 2)]⟩
  (.node ⟨316201, [(31, 1, 2), (5, 2, 5)]⟩
  .empty
  .empty)
  (.node ⟨319681, [(2, 6, 7), (37, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨323233, [(37, 1, 2), (2, 5, 5)]⟩
  (.node ⟨321301, [(3, 3, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨334333, [(251, 1, 2), (37, 1, 2)]⟩
  (.node ⟨328753, [(761, 1, 2)]⟩
  (.node ⟨326219, [(163109, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨331889, [(20743, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨336041, [(271, 1, 2), (31, 1, 2)]⟩
  (.node ⟨335641, [(2797, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨365929, [(193, 1, 2), (79, 1, 2)]⟩
  (.node ⟨346763, [(13337, 1, 2)]⟩
  (.node ⟨343373, [(85843, 1, 2)]⟩
  (.node ⟨337121, [(7, 2, 2), (43, 1, 2)]⟩
  (.node ⟨336769, [(877, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨340519, [(103, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨345041, [(227, 1, 2), (19, 1, 2)]⟩
  (.node ⟨343901, [(181, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨362851, [(59, 1, 2), (41, 1, 2)]⟩
  (.node ⟨354253, [(557, 1, 2), (53, 1, 2)]⟩
  (.node ⟨352133, [(151, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨358279, [(283, 1, 2), (211, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨365557, [(743, 1, 2)]⟩
  (.node ⟨364747, [(53, 1, 2), (37, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨376241, [(4703, 1, 2)]⟩
  (.node ⟨369013, [(191, 1, 2), (23, 1, 2)]⟩
  (.node ⟨367597, [(10211, 1, 2)]⟩
  (.node ⟨367369, [(15307, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨368633, [(71, 1, 2), (59, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨372049, [(337, 1, 2), (23, 1, 2)]⟩
  (.node ⟨370241, [(89, 1, 2), (2, 6, 3)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨378977, [(911, 1, 2)]⟩
  (.node ⟨378929, [(2153, 1, 2)]⟩
  (.node ⟨376969, [(139, 1, 2), (113, 1, 2)]⟩
  .empty
  .empty)
  .empty)
  (.node ⟨381629, [(179, 1, 2), (41, 1, 2)]⟩
  (.node ⟨381097, [(79, 1, 2), (67, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes55 : Table :=
  (.node ⟨250979, [(197, 1, 2), (7, 2, 2)]⟩
  (.node ⟨232153, [(569, 1, 2)]⟩
  (.node ⟨224911, [(7, 2, 2), (3, 3, 3)]⟩
  (.node ⟨221953, [(17, 2, 2), (2, 8, 5)]⟩
  (.node ⟨221281, [(461, 1, 2), (2, 5, 13)]⟩
  (.node ⟨219937, [(79, 1, 2), (2, 5, 5)]⟩
  .empty
  .empty)
  (.node ⟨221941, [(137, 1, 2), (3, 4, 5)]⟩
  .empty
  .empty))
  (.node ⟨222361, [(109, 1, 2), (17, 1, 2)]⟩
  (.node ⟨222161, [(2777, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨227977, [(59, 1, 2), (23, 1, 2)]⟩
  (.node ⟨226201, [(29, 1, 2), (5, 2, 2)]⟩
  (.node ⟨226189, [(103, 1, 2), (61, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨226433, [(2, 7, 3), (61, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨232117, [(29, 2, 2)]⟩
  (.node ⟨231961, [(1933, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨242119, [(13451, 1, 2)]⟩
  (.node ⟨238673, [(2131, 1, 2)]⟩
  (.node ⟨232961, [(2, 9, 3)]⟩
  (.node ⟨232891, [(1109, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨237733, [(1801, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨239521, [(499, 1, 2)]⟩
  (.node ⟨239017, [(433, 1, 2), (23, 1, 5)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨248627, [(59, 1, 2), (7, 2, 2)]⟩
  (.node ⟨246469, [(47, 1, 2), (23, 1, 2)]⟩
  (.node ⟨246209, [(3847, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨248569, [(10357, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨249367, [(139, 1, 2), (23, 1, 3)]⟩
  (.node ⟨248851, [(79, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨271849, [(241, 1, 2), (47, 1, 2)]⟩
  (.node ⟨257501, [(5, 4, 2)]⟩
  (.node ⟨252641, [(1579, 1, 2)]⟩
  (.node ⟨251609, [(4493, 1, 2)]⟩
  (.node ⟨251233, [(2617, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨251701, [(839, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨252881, [(109, 1, 2), (29, 1, 2)]⟩
  (.node ⟨252869, [(821, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨268927, [(337, 1, 2), (19, 1, 2)]⟩
  (.node ⟨267433, [(1013, 1, 2)]⟩
  (.node ⟨262681, [(199, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨268529, [(1291, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨270913, [(83, 1, 2), (2, 6, 5)]⟩
  (.node ⟨269473, [(401, 1, 2), (2, 5, 5)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨282097, [(653, 1, 2)]⟩
  (.node ⟨277549, [(229, 1, 2), (101, 1, 2)]⟩
  (.node ⟨272693, [(9739, 1, 2)]⟩
  (.node ⟨272263, [(45377, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨274951, [(47, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨281833, [(11743, 1, 2)]⟩
  (.node ⟨277993, [(3, 5, 2), (13, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨289241, [(1033, 1, 2)]⟩
  (.node ⟨286289, [(617, 1, 2)]⟩
  (.node ⟨285697, [(2, 10, 5)]⟩
  .empty
  .empty)
  (.node ⟨288577, [(167, 1, 2), (2, 6, 5)]⟩
  .empty
  .empty))
  (.node ⟨290993, [(1399, 1, 2)]⟩
  (.node ⟨290821, [(131, 1, 2), (37, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes54 : Table := .node ⟨293651, [(839, 1, 2)]⟩ primes55 primes56

def primes53 : Table :=
  (.node ⟨182713, [(331, 1, 2), (23, 1, 2)]⟩
  (.node ⟨172993, [(2, 6, 5), (53, 1, 2)]⟩
  (.node ⟨168673, [(251, 1, 2), (2, 5, 5)]⟩
  (.node ⟨166351, [(1109, 1, 2)]⟩
  (.node ⟨165103, [(3931, 1, 2)]⟩
  (.node ⟨164581, [(211, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨165601, [(2, 5, 11), (5, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨167953, [(3499, 1, 2)]⟩
  (.node ⟨167047, [(2531, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨172127, [(967, 1, 2)]⟩
  (.node ⟨171697, [(73, 1, 2), (7, 2, 2)]⟩
  (.node ⟨170057, [(733, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨171793, [(1193, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨172657, [(109, 1, 2), (2, 4, 5)]⟩
  (.node ⟨172357, [(271, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨178289, [(1013, 1, 2)]⟩
  (.node ⟨176329, [(79, 1, 2), (31, 1, 2)]⟩
  (.node ⟨174901, [(53, 1, 2), (5, 2, 3)]⟩
  (.node ⟨174877, [(59, 1, 2), (19, 1, 3)]⟩
  .empty
  .empty)
  (.node ⟨175961, [(83, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨177553, [(137, 1, 2), (3, 4, 2)]⟩
  (.node ⟨176549, [(101, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨182129, [(11383, 1, 2)]⟩
  (.node ⟨181813, [(139, 1, 2), (109, 1, 2)]⟩
  (.node ⟨179897, [(199, 1, 2), (113, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨182057, [(3251, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨182261, [(701, 1, 2)]⟩
  (.node ⟨182209, [(73, 1, 2), (2, 6, 7)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨202717, [(1877, 1, 2)]⟩
  (.node ⟨197207, [(653, 1, 2)]⟩
  (.node ⟨187441, [(71, 1, 2), (2, 4, 13)]⟩
  (.node ⟨185089, [(2, 8, 13), (241, 1, 2)]⟩
  (.node ⟨183797, [(45949, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨185177, [(293, 1, 2), (79, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨195049, [(3, 4, 2), (43, 1, 2)]⟩
  (.node ⟨190321, [(61, 1, 2), (2, 4, 7)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨199721, [(4993, 1, 2)]⟩
  (.node ⟨198193, [(4129, 1, 2)]⟩
  (.node ⟨197651, [(67, 1, 2), (59, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨198953, [(1913, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨202049, [(2, 6, 3), (41, 1, 2)]⟩
  (.node ⟨199729, [(73, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨212161, [(2, 6, 7), (17, 1, 2)]⟩
  (.node ⟨209813, [(52453, 1, 2)]⟩
  (.node ⟨206177, [(379, 1, 2), (2, 5, 3)]⟩
  (.node ⟨204857, [(883, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨209669, [(53, 1, 2), (43, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨210901, [(37, 1, 2), (5, 2, 2)]⟩
  (.node ⟨210601, [(3, 4, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨216233, [(179, 1, 2), (151, 1, 2)]⟩
  (.node ⟨215471, [(743, 1, 2)]⟩
  (.node ⟨213881, [(5347, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨215737, [(101, 1, 2), (89, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨219677, [(54919, 1, 2)]⟩
  (.node ⟨219599, [(1861, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes52 : Table :=
  (.node ⟨143401, [(239, 1, 2), (5, 2, 2)]⟩
  (.node ⟨134257, [(2797, 1, 2)]⟩
  (.node ⟨129641, [(463, 1, 2)]⟩
  (.node ⟨127669, [(10639, 1, 2)]⟩
  (.node ⟨126481, [(31, 1, 2), (17, 1, 2)]⟩
  (.node ⟨124769, [(557, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨127591, [(4253, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨128993, [(139, 1, 2), (2, 5, 3)]⟩
  (.node ⟨128321, [(401, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨133417, [(109, 1, 2), (17, 1, 2)]⟩
  (.node ⟨132049, [(131, 1, 2), (2, 4, 13)]⟩
  (.node ⟨129737, [(16217, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨132607, [(139, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨134161, [(43, 1, 2), (2, 4, 7)]⟩
  (.node ⟨134081, [(419, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨139753, [(647, 1, 2)]⟩
  (.node ⟨139121, [(47, 1, 2), (37, 1, 2)]⟩
  (.node ⟨138401, [(173, 1, 2), (2, 5, 3)]⟩
  (.node ⟨137209, [(5717, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨138493, [(3847, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨139663, [(7759, 1, 2)]⟩
  (.node ⟨139537, [(3, 3, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨142421, [(7121, 1, 2)]⟩
  (.node ⟨141269, [(35317, 1, 2)]⟩
  (.node ⟨140401, [(3, 3, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨141497, [(769, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨142697, [(17837, 1, 2)]⟩
  (.node ⟨142537, [(5939, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨152003, [(76001, 1, 2)]⟩
  (.node ⟨147089, [(317, 1, 2), (29, 1, 2)]⟩
  (.node ⟨146609, [(7, 2, 2), (17, 1, 2)]⟩
  (.node ⟨144569, [(1063, 1, 2)]⟩
  (.node ⟨144167, [(6553, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨145399, [(2203, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨147073, [(383, 1, 2), (2, 7, 5)]⟩
  (.node ⟨146989, [(1361, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨150151, [(5, 2, 2), (13, 1, 2), (11, 1, 2)]⟩
  (.node ⟨147671, [(14767, 1, 2)]⟩
  (.node ⟨147229, [(12269, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨148157, [(37039, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨151303, [(167, 1, 2), (151, 1, 2)]⟩
  (.node ⟨151153, [(67, 1, 2), (47, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨157649, [(167, 1, 3), (59, 1, 2)]⟩
  (.node ⟨155069, [(38767, 1, 2)]⟩
  (.node ⟨153529, [(6397, 1, 2)]⟩
  (.node ⟨152231, [(1171, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨154589, [(5521, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨157271, [(15727, 1, 2)]⟩
  (.node ⟨155821, [(53, 1, 2), (7, 2, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨163109, [(337, 1, 2), (11, 2, 2)]⟩
  (.node ⟨159737, [(487, 1, 2)]⟩
  (.node ⟨158881, [(331, 1, 2), (2, 5, 11)]⟩
  .empty
  .empty)
  (.node ⟨162881, [(509, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨163771, [(103, 1, 2), (53, 1, 2)]⟩
  (.node ⟨163151, [(251, 1, 2), (5, 2, 5)]⟩
  .empty
  .empty)
  .empty)))))

def primes51 : Table := .node ⟨164377, [(761, 1, 2)]⟩ primes52 primes53

def primes50 : Table := .node ⟨219829, [(2617, 1, 2)]⟩ primes51 primes54

def primes49 : Table := .node ⟨383633, [(23977, 1, 2)]⟩ primes50 primes57

def primes48 : Table :=
  (.node ⟨112129, [(2, 9, 7)]⟩
  (.node ⟨105449, [(269, 1, 2), (7, 2, 2)]⟩
  (.node ⟨102101, [(1021, 1, 2)]⟩
  (.node ⟨101489, [(6343, 1, 2)]⟩
  (.node ⟨101281, [(211, 1, 2), (2, 5, 7)]⟩
  (.node ⟨101279, [(641, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨101359, [(1877, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨102001, [(5, 3, 2), (17, 1, 2)]⟩
  (.node ⟨101513, [(12689, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨104561, [(1307, 1, 2)]⟩
  (.node ⟨103979, [(1061, 1, 2)]⟩
  (.node ⟨103553, [(809, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨104089, [(4337, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨105401, [(31, 1, 2), (5, 2, 2)]⟩
  (.node ⟨105337, [(19, 1, 2), (11, 1, 2), (3, 2, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨108457, [(4519, 1, 2)]⟩
  (.node ⟨106801, [(89, 1, 2), (5, 2, 2)]⟩
  (.node ⟨106129, [(67, 1, 2), (2, 4, 19)]⟩
  (.node ⟨105769, [(113, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨106297, [(103, 1, 2), (43, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨108301, [(19, 2, 2)]⟩
  (.node ⟨107693, [(109, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨110641, [(461, 1, 2)]⟩
  (.node ⟨110273, [(1723, 1, 2)]⟩
  (.node ⟨109397, [(3907, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨110569, [(271, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨110977, [(17, 2, 2), (2, 7, 5)]⟩
  (.node ⟨110753, [(3461, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨118361, [(269, 1, 2), (11, 1, 2)]⟩
  (.node ⟨115553, [(157, 1, 2), (2, 5, 3)]⟩
  (.node ⟨113989, [(59, 1, 2), (23, 1, 2)]⟩
  (.node ⟨112657, [(2347, 1, 2)]⟩
  (.node ⟨112253, [(211, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨113189, [(28297, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨114997, [(37, 2, 2)]⟩
  (.node ⟨114769, [(797, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨117427, [(19571, 1, 2)]⟩
  (.node ⟨116537, [(2081, 1, 2)]⟩
  (.node ⟨115631, [(373, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨116833, [(1217, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨118057, [(4919, 1, 2)]⟩
  (.node ⟨117497, [(773, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨122393, [(15299, 1, 2)]⟩
  (.node ⟨120689, [(397, 1, 2)]⟩
  (.node ⟨119953, [(7, 2, 3), (17, 1, 2)]⟩
  (.node ⟨118457, [(67, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨120641, [(2, 6, 3), (29, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨122173, [(10181, 1, 2)]⟩
  (.node ⟨120709, [(479, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨124213, [(941, 1, 2)]⟩
  (.node ⟨123719, [(8837, 1, 2)]⟩
  (.node ⟨123169, [(1283, 1, 2)]⟩
  .empty
  .empty)
  .empty)
  (.node ⟨124471, [(461, 1, 2)]⟩
  (.node ⟨124297, [(5179, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes47 : Table :=
  (.node ⟨90217, [(179, 1, 2), (3, 2, 7)]⟩
  (.node ⟨84089, [(457, 1, 2)]⟩
  (.node ⟨81457, [(1697, 1, 2)]⟩
  (.node ⟨80809, [(37, 1, 2), (13, 1, 2)]⟩
  (.node ⟨80273, [(173, 1, 2), (29, 1, 2)]⟩
  (.node ⟨79349, [(239, 1, 2), (83, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨80369, [(5023, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨80933, [(20233, 1, 2)]⟩
  (.node ⟨80849, [(163, 1, 2), (31, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨83389, [(6949, 1, 2)]⟩
  (.node ⟨82189, [(761, 1, 2)]⟩
  (.node ⟨81937, [(569, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨82913, [(2591, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨83969, [(2, 11, 3)]⟩
  (.node ⟨83537, [(227, 1, 2), (23, 1, 3)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨87313, [(107, 1, 2), (17, 1, 2)]⟩
  (.node ⟨86137, [(97, 1, 2), (37, 1, 2)]⟩
  (.node ⟨85817, [(631, 1, 2)]⟩
  (.node ⟨84697, [(3529, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨85843, [(251, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨87187, [(1321, 1, 2)]⟩
  (.node ⟨86269, [(79, 1, 2), (13, 1, 3)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨88129, [(3, 4, 5), (2, 6, 7)]⟩
  (.node ⟨87931, [(977, 1, 2)]⟩
  (.node ⟨87641, [(313, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨88019, [(6287, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨89681, [(59, 1, 2), (19, 1, 3)]⟩
  (.node ⟨89017, [(3709, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨96601, [(5, 2, 2), (23, 1, 2)]⟩
  (.node ⟨91153, [(211, 1, 2), (3, 3, 2)]⟩
  (.node ⟨91097, [(193, 1, 2), (59, 1, 2)]⟩
  (.node ⟨90529, [(41, 1, 2), (2, 5, 7)]⟩
  (.node ⟨90313, [(71, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨90641, [(103, 1, 2), (2, 4, 3)]⟩
  .empty
  .empty))
  (.node ⟨91129, [(3797, 1, 2)]⟩
  (.node ⟨91121, [(67, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨95617, [(2, 7, 5), (83, 1, 2)]⟩
  (.node ⟨92863, [(67, 1, 2), (11, 1, 2)]⟩
  (.node ⟨91513, [(41, 1, 2), (31, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨95581, [(3, 4, 2), (59, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨96281, [(83, 1, 2), (29, 1, 2)]⟩
  (.node ⟨95633, [(139, 1, 2), (43, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨99119, [(49559, 1, 2)]⟩
  (.node ⟨98737, [(11, 2, 2), (17, 1, 2)]⟩
  (.node ⟨97379, [(269, 1, 2), (181, 1, 2)]⟩
  (.node ⟨97301, [(139, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨97931, [(1399, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨98897, [(883, 1, 2)]⟩
  (.node ⟨98867, [(49433, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨100511, [(23, 2, 2)]⟩
  (.node ⟨99881, [(227, 1, 2), (11, 1, 2)]⟩
  (.node ⟨99397, [(251, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨100193, [(101, 1, 2), (2, 5, 3)]⟩
  .empty
  .empty))
  (.node ⟨100829, [(277, 1, 2), (13, 1, 2)]⟩
  (.node ⟨100769, [(67, 1, 2), (47, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes46 : Table := .node ⟨100957, [(179, 1, 2), (47, 1, 2)]⟩ primes47 primes48

def primes45 : Table :=
  (.node ⟨69481, [(193, 1, 2), (3, 2, 2)]⟩
  (.node ⟨66697, [(397, 1, 2)]⟩
  (.node ⟨63667, [(3, 5, 2), (131, 1, 2)]⟩
  (.node ⟨62213, [(151, 1, 2), (103, 1, 2)]⟩
  (.node ⟨61169, [(3823, 1, 2)]⟩
  (.node ⟨61151, [(1223, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨61487, [(433, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨63073, [(73, 1, 2), (2, 5, 5)]⟩
  (.node ⟨62761, [(523, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨65729, [(79, 1, 2), (2, 6, 3)]⟩
  (.node ⟨65393, [(67, 1, 2), (61, 1, 2)]⟩
  (.node ⟨64153, [(3, 6, 3)]⟩
  .empty
  .empty)
  (.node ⟨65521, [(2, 4, 17), (13, 1, 2), (3, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨66571, [(317, 1, 2)]⟩
  (.node ⟨65761, [(137, 1, 2), (2, 5, 7)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨67801, [(113, 1, 2), (5, 2, 2)]⟩
  (.node ⟨67129, [(2797, 1, 2)]⟩
  (.node ⟨67073, [(2, 9, 3)]⟩
  (.node ⟨66721, [(139, 1, 2), (2, 5, 11)]⟩
  .empty
  .empty)
  (.node ⟨67121, [(839, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨67499, [(33749, 1, 2)]⟩
  (.node ⟨67141, [(373, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨68521, [(571, 1, 2)]⟩
  (.node ⟨68213, [(17053, 1, 2)]⟩
  (.node ⟨67867, [(11311, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨68473, [(317, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨69073, [(1439, 1, 2)]⟩
  (.node ⟨68767, [(157, 1, 2), (73, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨75167, [(59, 1, 2), (7, 2, 3)]⟩
  (.node ⟨72889, [(3037, 1, 2)]⟩
  (.node ⟨70969, [(2957, 1, 2)]⟩
  (.node ⟨70201, [(3, 3, 2), (5, 2, 2)]⟩
  (.node ⟨69737, [(379, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨70529, [(2, 7, 3), (29, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨72313, [(131, 1, 2), (23, 1, 2)]⟩
  (.node ⟨72227, [(67, 1, 2), (7, 2, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨74353, [(1549, 1, 2)]⟩
  (.node ⟨73037, [(31, 2, 2)]⟩
  (.node ⟨72977, [(4561, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨74017, [(257, 1, 2), (2, 5, 5)]⟩
  .empty
  .empty))
  (.node ⟨74941, [(1249, 1, 2)]⟩
  (.node ⟨74929, [(223, 1, 2), (2, 4, 11)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨76961, [(37, 1, 2), (2, 5, 3)]⟩
  (.node ⟨76001, [(5, 3, 2), (2, 5, 3)]⟩
  (.node ⟨75577, [(67, 1, 2), (47, 1, 2)]⟩
  (.node ⟨75169, [(3, 4, 3), (2, 5, 7)]⟩
  .empty
  .empty)
  (.node ⟨75833, [(9479, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨76561, [(29, 1, 2), (2, 4, 17)]⟩
  (.node ⟨76081, [(317, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨78137, [(9767, 1, 2)]⟩
  (.node ⟨77279, [(38639, 1, 2)]⟩
  (.node ⟨77137, [(1607, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨77713, [(1619, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨78721, [(2, 7, 7), (41, 1, 2)]⟩
  (.node ⟨78467, [(39233, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes44 : Table :=
  (.node ⟨54497, [(131, 1, 2), (2, 5, 3)]⟩
  (.node ⟨51769, [(719, 1, 2)]⟩
  (.node ⟨51217, [(97, 1, 2), (2, 4, 5)]⟩
  (.node ⟨50647, [(367, 1, 2)]⟩
  (.node ⟨50111, [(5011, 1, 2)]⟩
  (.node ⟨49891, [(1663, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨50129, [(241, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨51001, [(5, 3, 3), (17, 1, 2)]⟩
  (.node ⟨50969, [(277, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨51361, [(107, 1, 2), (2, 5, 11)]⟩
  (.node ⟨51257, [(149, 1, 2), (43, 1, 2)]⟩
  (.node ⟨51229, [(1423, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨51349, [(389, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨51719, [(1361, 1, 2)]⟩
  (.node ⟨51521, [(2, 6, 3), (23, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨52721, [(659, 1, 2)]⟩
  (.node ⟨52321, [(109, 1, 2), (2, 5, 7)]⟩
  (.node ⟨52147, [(2897, 1, 2)]⟩
  (.node ⟨52081, [(31, 1, 2), (2, 4, 11)]⟩
  .empty
  .empty)
  (.node ⟨52289, [(2, 6, 3), (43, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨52697, [(941, 1, 2)]⟩
  (.node ⟨52453, [(47, 1, 2), (31, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨53401, [(89, 1, 2), (5, 2, 2)]⟩
  (.node ⟨53149, [(103, 1, 2), (43, 1, 2)]⟩
  (.node ⟨52937, [(509, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨53201, [(5, 2, 2), (19, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨54293, [(277, 1, 2)]⟩
  (.node ⟨53777, [(3361, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨57587, [(28793, 1, 2)]⟩
  (.node ⟨55901, [(43, 1, 2), (5, 2, 2)]⟩
  (.node ⟨54919, [(3, 5, 3)]⟩
  (.node ⟨54541, [(101, 1, 2), (3, 3, 2)]⟩
  (.node ⟨54521, [(47, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨54833, [(149, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨55849, [(179, 1, 2), (13, 1, 2)]⟩
  (.node ⟨55711, [(619, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨57041, [(31, 1, 2), (23, 1, 2)]⟩
  (.node ⟨56509, [(277, 1, 2)]⟩
  (.node ⟨56503, [(73, 1, 2), (43, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨56921, [(1423, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨57427, [(563, 1, 2)]⟩
  (.node ⟨57193, [(2383, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨59399, [(1747, 1, 2)]⟩
  (.node ⟨58129, [(173, 1, 2), (2, 4, 13)]⟩
  (.node ⟨57787, [(9631, 1, 2)]⟩
  (.node ⟨57601, [(2, 8, 7)]⟩
  .empty
  .empty)
  (.node ⟨58073, [(61, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨59029, [(4919, 1, 2)]⟩
  (.node ⟨58417, [(1217, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨60497, [(199, 1, 2), (19, 1, 2)]⟩
  (.node ⟨59419, [(3301, 1, 2)]⟩
  (.node ⟨59417, [(1061, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨60331, [(2011, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨60689, [(3793, 1, 2)]⟩
  (.node ⟨60661, [(337, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes43 : Table := .node ⟨61129, [(283, 1, 2)]⟩ primes44 primes45

def primes42 : Table := .node ⟨78737, [(37, 1, 2), (19, 1, 2)]⟩ primes43 primes46

def primes41 : Table :=
  (.node ⟨43721, [(1093, 1, 2)]⟩
  (.node ⟨41809, [(67, 1, 2), (2, 4, 7)]⟩
  (.node ⟨41051, [(821, 1, 2)]⟩
  (.node ⟨40961, [(2, 13, 3)]⟩
  (.node ⟨40813, [(179, 1, 2), (19, 1, 2)]⟩
  (.node ⟨40429, [(1123, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨40897, [(71, 1, 2), (2, 6, 5)]⟩
  .empty
  .empty))
  (.node ⟨41047, [(6841, 1, 2)]⟩
  (.node ⟨40993, [(61, 1, 2), (2, 5, 5)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨41617, [(17, 2, 2)]⟩
  (.node ⟨41161, [(7, 3, 3)]⟩
  (.node ⟨41149, [(127, 1, 2), (3, 4, 2)]⟩
  .empty
  .empty)
  (.node ⟨41203, [(109, 1, 2), (3, 3, 3)]⟩
  .empty
  .empty))
  (.node ⟨41777, [(373, 1, 2)]⟩
  (.node ⟨41641, [(347, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨42569, [(313, 1, 2)]⟩
  (.node ⟨42209, [(1319, 1, 2)]⟩
  (.node ⟨41953, [(2, 5, 5), (23, 1, 2)]⟩
  (.node ⟨41941, [(233, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨41969, [(61, 1, 2), (43, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨42409, [(31, 1, 2), (19, 1, 2)]⟩
  (.node ⟨42373, [(107, 1, 3), (11, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨43177, [(257, 1, 2)]⟩
  (.node ⟨42929, [(2683, 1, 2)]⟩
  (.node ⟨42737, [(2671, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨42961, [(179, 1, 2), (2, 4, 11)]⟩
  .empty
  .empty))
  (.node ⟨43669, [(1213, 1, 2)]⟩
  (.node ⟨43457, [(97, 1, 2), (2, 6, 3)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨45949, [(547, 1, 2)]⟩
  (.node ⟨45121, [(2, 6, 7), (47, 1, 2)]⟩
  (.node ⟨44729, [(5591, 1, 2)]⟩
  (.node ⟨44017, [(131, 1, 2), (2, 4, 5)]⟩
  (.node ⟨43933, [(523, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨44533, [(1237, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨45013, [(11, 2, 2), (31, 1, 2)]⟩
  (.node ⟨44753, [(2797, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨45557, [(1627, 1, 2)]⟩
  (.node ⟨45377, [(709, 1, 2)]⟩
  (.node ⟨45263, [(61, 1, 2), (53, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨45553, [(73, 1, 2), (2, 4, 5)]⟩
  .empty
  .empty))
  (.node ⟨45841, [(191, 1, 2), (2, 4, 7)]⟩
  (.node ⟨45817, [(83, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨47623, [(7937, 1, 2)]⟩
  (.node ⟨46559, [(23279, 1, 2)]⟩
  (.node ⟨46093, [(167, 1, 2), (23, 1, 2)]⟩
  (.node ⟨46049, [(1439, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨46477, [(1291, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨47297, [(739, 1, 2)]⟩
  (.node ⟨47057, [(173, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨49177, [(683, 1, 2)]⟩
  (.node ⟨49033, [(227, 1, 2)]⟩
  (.node ⟨48781, [(271, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨49169, [(439, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨49433, [(167, 1, 2), (37, 1, 2)]⟩
  (.node ⟨49369, [(11, 2, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes40 : Table :=
  (.node ⟨36781, [(613, 1, 2)]⟩
  (.node ⟨34369, [(179, 1, 2), (2, 6, 7)]⟩
  (.node ⟨33749, [(59, 1, 2), (13, 1, 2)]⟩
  (.node ⟨33641, [(29, 2, 2)]⟩
  (.node ⟨33623, [(16811, 1, 2)]⟩
  (.node ⟨33601, [(2, 6, 11), (5, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨33629, [(1201, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨33721, [(281, 1, 2)]⟩
  (.node ⟨33703, [(137, 1, 2), (41, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨34129, [(79, 1, 2), (3, 3, 2)]⟩
  (.node ⟨33941, [(1697, 1, 2)]⟩
  (.node ⟨33893, [(229, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨34033, [(709, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨34327, [(1907, 1, 2)]⟩
  (.node ⟨34157, [(8539, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨35521, [(2, 6, 7), (37, 1, 2)]⟩
  (.node ⟨34819, [(829, 1, 2)]⟩
  (.node ⟨34667, [(17333, 1, 2)]⟩
  (.node ⟨34537, [(1439, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨34673, [(197, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨35317, [(109, 1, 2), (3, 4, 5)]⟩
  (.node ⟨35201, [(2, 7, 3), (5, 2, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨36473, [(97, 1, 2), (47, 1, 2)]⟩
  (.node ⟨35993, [(409, 1, 2)]⟩
  (.node ⟨35591, [(3559, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨36451, [(3, 6, 2)]⟩
  .empty
  .empty))
  (.node ⟨36697, [(139, 1, 2), (11, 1, 2)]⟩
  (.node ⟨36671, [(193, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨38569, [(1607, 1, 2)]⟩
  (.node ⟨37361, [(467, 1, 2)]⟩
  (.node ⟨37003, [(881, 1, 2)]⟩
  (.node ⟨36887, [(18443, 1, 2)]⟩
  (.node ⟨36809, [(107, 1, 2), (43, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨36913, [(769, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨37313, [(2, 6, 3), (53, 1, 2)]⟩
  (.node ⟨37039, [(6173, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨37649, [(181, 1, 2), (2, 4, 3)]⟩
  (.node ⟨37489, [(71, 1, 2), (2, 4, 19)]⟩
  (.node ⟨37409, [(167, 1, 2), (2, 5, 3)]⟩
  .empty
  .empty)
  (.node ⟨37573, [(101, 1, 2), (31, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨38449, [(89, 1, 2), (3, 3, 2)]⟩
  (.node ⟨38273, [(2, 7, 3), (23, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨39233, [(613, 1, 2)]⟩
  (.node ⟨38953, [(541, 1, 2)]⟩
  (.node ⟨38767, [(71, 1, 2), (13, 1, 2)]⟩
  (.node ⟨38639, [(19319, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨38833, [(809, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨39097, [(181, 1, 2), (3, 3, 3)]⟩
  (.node ⟨39041, [(2, 7, 3), (61, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨39841, [(83, 1, 2), (2, 5, 11)]⟩
  (.node ⟨39619, [(71, 1, 2), (31, 1, 2)]⟩
  (.node ⟨39313, [(3, 3, 2), (2, 4, 5)]⟩
  .empty
  .empty)
  (.node ⟨39733, [(43, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨40153, [(239, 1, 2)]⟩
  (.node ⟨39989, [(769, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes39 : Table := .node ⟨40193, [(2, 8, 3)]⟩ primes40 primes41

def primes38 : Table :=
  (.node ⟨31033, [(431, 1, 2)]⟩
  (.node ⟨29311, [(977, 1, 2)]⟩
  (.node ⟨28597, [(2383, 1, 2)]⟩
  (.node ⟨28439, [(241, 1, 2)]⟩
  (.node ⟨28201, [(47, 1, 2), (5, 2, 2)]⟩
  (.node ⟨28069, [(2339, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨28297, [(131, 1, 2), (3, 3, 3)]⟩
  .empty
  .empty))
  (.node ⟨28537, [(41, 1, 2), (29, 1, 2)]⟩
  (.node ⟨28513, [(3, 4, 2), (2, 5, 5)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨29009, [(7, 2, 2), (37, 1, 2)]⟩
  (.node ⟨28697, [(211, 1, 2)]⟩
  (.node ⟨28657, [(199, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨28793, [(61, 1, 2), (59, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨29297, [(1831, 1, 2)]⟩
  (.node ⟨29209, [(1217, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨30013, [(61, 1, 2), (41, 1, 2)]⟩
  (.node ⟨29569, [(2, 7, 13), (11, 1, 2)]⟩
  (.node ⟨29389, [(79, 1, 2), (31, 1, 2)]⟩
  (.node ⟨29363, [(277, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨29537, [(71, 1, 2), (2, 5, 3)]⟩
  .empty
  .empty))
  (.node ⟨29837, [(7459, 1, 2)]⟩
  (.node ⟨29633, [(463, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨30517, [(2543, 1, 2)]⟩
  (.node ⟨30181, [(503, 1, 2)]⟩
  (.node ⟨30097, [(19, 1, 2), (2, 4, 5)]⟩
  .empty
  .empty)
  (.node ⟨30313, [(421, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨30977, [(2, 8, 3)]⟩
  (.node ⟨30697, [(1279, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨32363, [(1471, 1, 2)]⟩
  (.node ⟨31769, [(19, 2, 2)]⟩
  (.node ⟨31531, [(1051, 1, 2)]⟩
  (.node ⟨31379, [(541, 1, 2)]⟩
  (.node ⟨31051, [(3, 3, 2), (5, 2, 3)]⟩
  .empty
  .empty)
  (.node ⟨31393, [(109, 1, 2), (2, 5, 5)]⟩
  .empty
  .empty))
  (.node ⟨31727, [(547, 1, 2)]⟩
  (.node ⟨31601, [(79, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨32257, [(2, 9, 5)]⟩
  (.node ⟨32077, [(3, 6, 2)]⟩
  (.node ⟨32057, [(4007, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨32143, [(487, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨32353, [(337, 1, 2)]⟩
  (.node ⟨32297, [(367, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨32999, [(2357, 1, 2)]⟩
  (.node ⟨32533, [(2711, 1, 2)]⟩
  (.node ⟨32443, [(5407, 1, 2)]⟩
  (.node ⟨32401, [(3, 4, 2), (5, 2, 3)]⟩
  .empty
  .empty)
  (.node ⟨32531, [(3253, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨32993, [(1031, 1, 2)]⟩
  (.node ⟨32561, [(37, 1, 2), (2, 4, 3)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨33347, [(16673, 1, 2)]⟩
  (.node ⟨33091, [(1103, 1, 2)]⟩
  (.node ⟨33013, [(131, 1, 2), (3, 2, 5)]⟩
  .empty
  .empty)
  (.node ⟨33211, [(3, 4, 2), (41, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨33377, [(149, 1, 2), (2, 5, 3)]⟩
  (.node ⟨33349, [(397, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes37 : Table :=
  (.node ⟨26029, [(241, 1, 2)]⟩
  (.node ⟨24793, [(1033, 1, 2)]⟩
  (.node ⟨23857, [(71, 1, 2), (2, 4, 5)]⟩
  (.node ⟨23599, [(3, 3, 3), (23, 1, 2)]⟩
  (.node ⟨23561, [(31, 1, 2), (19, 1, 2)]⟩
  (.node ⟨23537, [(1471, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨23581, [(131, 1, 2), (3, 2, 3)]⟩
  .empty
  .empty))
  (.node ⟨23833, [(331, 1, 2)]⟩
  (.node ⟨23761, [(3, 3, 2), (2, 4, 7)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨24337, [(13, 2, 2)]⟩
  (.node ⟨23917, [(1993, 1, 2)]⟩
  (.node ⟨23873, [(373, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨23977, [(3, 4, 3), (37, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨24697, [(7, 3, 2)]⟩
  (.node ⟨24473, [(23, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨25219, [(467, 1, 2)]⟩
  (.node ⟨25073, [(1567, 1, 2)]⟩
  (.node ⟨24877, [(691, 1, 2)]⟩
  (.node ⟨24851, [(71, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨24907, [(593, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨25153, [(131, 1, 2), (2, 6, 5)]⟩
  (.node ⟨25121, [(157, 1, 2), (2, 5, 3)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨25673, [(3209, 1, 2)]⟩
  (.node ⟨25633, [(89, 1, 2), (2, 5, 5)]⟩
  (.node ⟨25609, [(97, 1, 2), (11, 1, 3)]⟩
  .empty
  .empty)
  (.node ⟨25639, [(4273, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨25793, [(2, 6, 3), (31, 1, 2)]⟩
  (.node ⟨25703, [(181, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨26669, [(113, 1, 2), (59, 1, 2)]⟩
  (.node ⟨26321, [(47, 1, 2), (2, 4, 3)]⟩
  (.node ⟨26227, [(47, 1, 3), (31, 1, 2)]⟩
  (.node ⟨26113, [(2, 9, 5)]⟩
  (.node ⟨26041, [(31, 1, 2), (2, 3, 13)]⟩
  .empty
  .empty)
  (.node ⟨26153, [(467, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨26309, [(6577, 1, 2)]⟩
  (.node ⟨26237, [(937, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨26497, [(2, 7, 5), (23, 1, 2)]⟩
  (.node ⟨26417, [(127, 1, 2), (2, 4, 3)]⟩
  (.node ⟨26393, [(3299, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨26449, [(29, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨26641, [(37, 1, 2), (2, 4, 7)]⟩
  (.node ⟨26633, [(3329, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨26993, [(241, 1, 2)]⟩
  (.node ⟨26737, [(557, 1, 2)]⟩
  (.node ⟨26693, [(6673, 1, 2)]⟩
  (.node ⟨26681, [(29, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨26701, [(89, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨26849, [(839, 1, 2)]⟩
  (.node ⟨26777, [(3347, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨27427, [(653, 1, 2)]⟩
  (.node ⟨27361, [(2, 5, 7), (19, 1, 2)]⟩
  (.node ⟨27059, [(163, 1, 2), (83, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨27397, [(761, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨27793, [(193, 1, 2)]⟩
  (.node ⟨27457, [(2, 6, 5), (13, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes36 : Table := .node ⟨28001, [(5, 3, 2), (2, 5, 3)]⟩ primes37 primes38

def primes35 : Table := .node ⟨33413, [(8353, 1, 2)]⟩ primes36 primes39

def primes34 : Table := .node ⟨49559, [(349, 1, 2)]⟩ primes35 primes42

def primes33 : Table := .node ⟨124633, [(577, 1, 2)]⟩ primes34 primes49

def primes32 : Table :=
  (.node ⟨21589, [(257, 1, 2)]⟩
  (.node ⟨20431, [(227, 1, 2)]⟩
  (.node ⟨20143, [(373, 1, 2)]⟩
  (.node ⟨19697, [(1231, 1, 2)]⟩
  (.node ⟨19571, [(103, 1, 2), (19, 1, 2)]⟩
  (.node ⟨19553, [(47, 1, 2), (2, 5, 3)]⟩
  .empty
  .empty)
  (.node ⟨19681, [(41, 1, 2), (2, 5, 11)]⟩
  .empty
  .empty))
  (.node ⟨19763, [(241, 1, 2)]⟩
  (.node ⟨19709, [(379, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨20297, [(59, 1, 2), (43, 1, 2)]⟩
  (.node ⟨20201, [(101, 1, 2), (5, 2, 2)]⟩
  (.node ⟨20161, [(2, 6, 13), (3, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨20233, [(281, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨20393, [(2549, 1, 2)]⟩
  (.node ⟨20369, [(67, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨21169, [(7, 2, 3), (3, 3, 3)]⟩
  (.node ⟨20743, [(3457, 1, 2)]⟩
  (.node ⟨20593, [(2, 4, 5), (13, 1, 2)]⟩
  (.node ⟨20521, [(3, 3, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨20719, [(1151, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨21121, [(2, 7, 17), (11, 1, 2)]⟩
  (.node ⟨20897, [(653, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨21433, [(47, 1, 2), (19, 1, 2)]⟩
  (.node ⟨21401, [(107, 1, 2), (5, 2, 3)]⟩
  (.node ⟨21379, [(509, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨21419, [(10709, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨21577, [(31, 1, 2), (29, 1, 2)]⟩
  (.node ⟨21481, [(179, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨22777, [(73, 1, 2), (13, 1, 2)]⟩
  (.node ⟨22273, [(2, 8, 5)]⟩
  (.node ⟨22073, [(89, 1, 2), (31, 1, 2)]⟩
  (.node ⟨21673, [(43, 1, 2), (3, 2, 2)]⟩
  (.node ⟨21649, [(41, 1, 2), (2, 4, 7)]⟩
  .empty
  .empty)
  (.node ⟨21817, [(101, 1, 2), (3, 3, 2)]⟩
  .empty
  .empty))
  (.node ⟨22193, [(73, 1, 2), (19, 1, 2)]⟩
  (.node ⟨22147, [(3691, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨22531, [(751, 1, 2)]⟩
  (.node ⟨22409, [(2801, 1, 2)]⟩
  (.node ⟨22369, [(233, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨22481, [(281, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨22699, [(97, 1, 2), (13, 1, 3)]⟩
  (.node ⟨22679, [(29, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨23201, [(2, 5, 3), (29, 1, 2)]⟩
  (.node ⟨23057, [(131, 1, 2), (2, 4, 3)]⟩
  (.node ⟨22937, [(61, 1, 2), (47, 1, 2)]⟩
  (.node ⟨22921, [(191, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨23041, [(2, 9, 11)]⟩
  .empty
  .empty))
  (.node ⟨23197, [(1933, 1, 2)]⟩
  (.node ⟨23081, [(577, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨23369, [(127, 1, 2), (23, 1, 2)]⟩
  (.node ⟨23291, [(137, 1, 2), (17, 1, 2)]⟩
  (.node ⟨23279, [(113, 1, 2), (103, 1, 3)]⟩
  .empty
  .empty)
  .empty)
  (.node ⟨23417, [(2927, 1, 2)]⟩
  (.node ⟨23371, [(41, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes31 : Table :=
  (.node ⟨17749, [(29, 1, 2), (17, 1, 2)]⟩
  (.node ⟨16673, [(521, 1, 2)]⟩
  (.node ⟨16097, [(503, 1, 2)]⟩
  (.node ⟨15791, [(1579, 1, 2)]⟩
  (.node ⟨15749, [(127, 1, 2)]⟩
  (.node ⟨15737, [(281, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨15773, [(3943, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨16069, [(103, 1, 2), (13, 1, 2)]⟩
  (.node ⟨15817, [(659, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨16433, [(79, 1, 2), (2, 4, 3)]⟩
  (.node ⟨16273, [(113, 1, 2), (2, 4, 5)]⟩
  (.node ⟨16217, [(2027, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨16333, [(1361, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨16657, [(347, 1, 2)]⟩
  (.node ⟨16447, [(2741, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨17333, [(619, 1, 2)]⟩
  (.node ⟨17053, [(7, 2, 2), (29, 1, 2)]⟩
  (.node ⟨16981, [(283, 1, 2)]⟩
  (.node ⟨16811, [(41, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨16993, [(59, 1, 2), (2, 5, 5)]⟩
  .empty
  .empty))
  (.node ⟨17291, [(19, 1, 2), (13, 1, 2)]⟩
  (.node ⟨17137, [(17, 1, 2), (2, 4, 5)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨17579, [(47, 1, 2), (17, 1, 2)]⟩
  (.node ⟨17519, [(461, 1, 2)]⟩
  (.node ⟨17351, [(347, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨17569, [(61, 1, 2), (2, 5, 7)]⟩
  .empty
  .empty))
  (.node ⟨17713, [(41, 1, 2), (3, 3, 2)]⟩
  (.node ⟨17681, [(17, 1, 2), (2, 4, 3)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨18379, [(1021, 1, 2)]⟩
  (.node ⟨18061, [(43, 1, 2), (7, 1, 2)]⟩
  (.node ⟨17903, [(8951, 1, 2)]⟩
  (.node ⟨17837, [(7, 3, 2)]⟩
  (.node ⟨17761, [(37, 1, 2), (2, 5, 11)]⟩
  .empty
  .empty)
  (.node ⟨17881, [(149, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨17987, [(23, 2, 2)]⟩
  (.node ⟨17921, [(2, 9, 3)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨18313, [(109, 1, 2), (2, 3, 5)]⟩
  (.node ⟨18289, [(127, 1, 2), (2, 4, 7)]⟩
  (.node ⟨18089, [(19, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨18307, [(113, 1, 2), (3, 4, 11)]⟩
  .empty
  .empty))
  (.node ⟨18353, [(37, 1, 2), (31, 1, 2)]⟩
  (.node ⟨18329, [(79, 1, 2), (29, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨19081, [(53, 1, 2), (3, 2, 3)]⟩
  (.node ⟨18457, [(769, 1, 2)]⟩
  (.node ⟨18433, [(2, 11, 5)]⟩
  (.node ⟨18401, [(2, 5, 3), (5, 2, 3)]⟩
  .empty
  .empty)
  (.node ⟨18443, [(9221, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨18869, [(89, 1, 2), (53, 1, 2)]⟩
  (.node ⟨18517, [(1543, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨19319, [(743, 1, 2)]⟩
  (.node ⟨19183, [(139, 1, 2)]⟩
  (.node ⟨19087, [(3181, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨19289, [(2411, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨19421, [(971, 1, 2)]⟩
  (.node ⟨19417, [(809, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes30 : Table := .node ⟨19457, [(2, 10, 3)]⟩ primes31 primes32

def primes29 : Table :=
  (.node ⟨14633, [(59, 1, 2), (31, 1, 2)]⟩
  (.node ⟨13913, [(47, 1, 2), (37, 1, 2)]⟩
  (.node ⟨13577, [(1697, 1, 2)]⟩
  (.node ⟨13381, [(223, 1, 2)]⟩
  (.node ⟨13313, [(2, 10, 3)]⟩
  (.node ⟨13309, [(1109, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨13337, [(1667, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨13451, [(269, 1, 2)]⟩
  (.node ⟨13441, [(2, 7, 11)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨13681, [(19, 1, 2), (2, 4, 7)]⟩
  (.node ⟨13633, [(71, 1, 2), (2, 6, 5)]⟩
  (.node ⟨13597, [(103, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨13649, [(853, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨13877, [(3469, 1, 2)]⟩
  (.node ⟨13729, [(2, 5, 17), (13, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨14321, [(179, 1, 2)]⟩
  (.node ⟨14149, [(131, 1, 2)]⟩
  (.node ⟨14057, [(251, 1, 2)]⟩
  (.node ⟨13997, [(3499, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨14081, [(2, 8, 3)]⟩
  .empty
  .empty))
  (.node ⟨14249, [(137, 1, 2)]⟩
  (.node ⟨14177, [(443, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨14449, [(43, 1, 3), (2, 4, 11)]⟩
  (.node ⟨14389, [(109, 1, 2), (11, 1, 2)]⟩
  (.node ⟨14369, [(449, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨14401, [(2, 6, 11), (5, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨14593, [(2, 8, 5)]⟩
  (.node ⟨14561, [(2, 5, 3), (13, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨15217, [(317, 1, 2)]⟩
  (.node ⟨14821, [(19, 1, 2), (13, 1, 2)]⟩
  (.node ⟨14737, [(307, 1, 2)]⟩
  (.node ⟨14657, [(229, 1, 2)]⟩
  (.node ⟨14639, [(563, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨14723, [(433, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨14767, [(107, 1, 2), (23, 1, 2)]⟩
  (.node ⟨14753, [(461, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨15073, [(157, 1, 2)]⟩
  (.node ⟨14897, [(7, 2, 2), (19, 1, 2)]⟩
  (.node ⟨14879, [(173, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨14929, [(311, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨15137, [(43, 1, 2), (2, 5, 3)]⟩
  (.node ⟨15121, [(3, 3, 2), (2, 4, 11)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨15497, [(149, 1, 2)]⟩
  (.node ⟨15377, [(31, 2, 2)]⟩
  (.node ⟨15307, [(2551, 1, 2)]⟩
  (.node ⟨15299, [(7649, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨15349, [(1279, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨15473, [(967, 1, 2)]⟩
  (.node ⟨15401, [(5, 2, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨15607, [(17, 2, 2)]⟩
  (.node ⟨15569, [(139, 1, 2)]⟩
  (.node ⟨15541, [(37, 1, 2), (7, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨15601, [(5, 2, 2), (2, 4, 7)]⟩
  .empty
  .empty))
  (.node ⟨15641, [(23, 1, 2), (17, 1, 2)]⟩
  (.node ⟨15629, [(3907, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes28 : Table :=
  (.node ⟨12377, [(17, 1, 2), (13, 1, 2)]⟩
  (.node ⟨11953, [(83, 1, 2), (2, 4, 5)]⟩
  (.node ⟨11777, [(2, 9, 3)]⟩
  (.node ⟨11617, [(11, 2, 2)]⟩
  (.node ⟨11497, [(479, 1, 2)]⟩
  (.node ⟨11489, [(359, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨11587, [(1931, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨11743, [(103, 1, 2), (19, 1, 2)]⟩
  (.node ⟨11677, [(139, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨11813, [(2953, 1, 2)]⟩
  (.node ⟨11789, [(421, 1, 2)]⟩
  (.node ⟨11783, [(137, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨11801, [(59, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨11941, [(199, 1, 2)]⟩
  (.node ⟨11909, [(229, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨12157, [(1013, 1, 2)]⟩
  (.node ⟨12071, [(71, 1, 2), (17, 1, 2)]⟩
  (.node ⟨11969, [(2, 6, 3), (17, 1, 2)]⟩
  (.node ⟨11959, [(1993, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨12041, [(43, 1, 2), (2, 3, 3)]⟩
  .empty
  .empty))
  (.node ⟨12113, [(757, 1, 2)]⟩
  (.node ⟨12101, [(11, 2, 3)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨12269, [(3067, 1, 2)]⟩
  (.node ⟨12203, [(6101, 1, 2)]⟩
  (.node ⟨12161, [(2, 7, 3)]⟩
  .empty
  .empty)
  (.node ⟨12211, [(37, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨12373, [(1031, 1, 2)]⟩
  (.node ⟨12289, [(2, 12, 11)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨12721, [(53, 1, 2), (2, 4, 13)]⟩
  (.node ⟨12553, [(523, 1, 2)]⟩
  (.node ⟨12473, [(1559, 1, 2)]⟩
  (.node ⟨12433, [(37, 1, 2), (2, 4, 5)]⟩
  (.node ⟨12409, [(47, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨12457, [(173, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨12497, [(71, 1, 2), (2, 4, 3)]⟩
  (.node ⟨12491, [(1249, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨12689, [(61, 1, 2), (2, 4, 3)]⟩
  (.node ⟨12613, [(1051, 1, 2)]⟩
  (.node ⟨12577, [(131, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨12637, [(3, 5, 2)]⟩
  .empty
  .empty))
  (.node ⟨12713, [(227, 1, 2)]⟩
  (.node ⟨12697, [(23, 2, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨12973, [(47, 1, 2), (23, 1, 2)]⟩
  (.node ⟨12889, [(179, 1, 2)]⟩
  (.node ⟨12829, [(1069, 1, 2)]⟩
  (.node ⟨12809, [(1601, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨12841, [(107, 1, 2), (2, 3, 7)]⟩
  .empty
  .empty))
  (.node ⟨12967, [(2161, 1, 2)]⟩
  (.node ⟨12941, [(647, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨13049, [(233, 1, 2)]⟩
  (.node ⟨13009, [(271, 1, 2)]⟩
  (.node ⟨12983, [(6491, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨13037, [(3259, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨13147, [(313, 1, 2)]⟩
  (.node ⟨13093, [(1091, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes27 : Table := .node ⟨13249, [(2, 6, 7), (23, 1, 2)]⟩ primes28 primes29

def primes26 : Table := .node ⟨15727, [(2621, 1, 2)]⟩ primes27 primes30

def primes25 : Table :=
  (.node ⟨10529, [(47, 1, 2), (2, 5, 3)]⟩
  (.node ⟨10039, [(239, 1, 2)]⟩
  (.node ⟨9803, [(13, 2, 2)]⟩
  (.node ⟨9767, [(257, 1, 2)]⟩
  (.node ⟨9739, [(541, 1, 2)]⟩
  (.node ⟨9733, [(811, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨9749, [(2437, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨9791, [(89, 1, 2), (11, 1, 2)]⟩
  (.node ⟨9781, [(163, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨9931, [(331, 1, 2)]⟩
  (.node ⟨9883, [(3, 4, 2), (61, 1, 2)]⟩
  (.node ⟨9857, [(2, 7, 3)]⟩
  .empty
  .empty)
  (.node ⟨9887, [(4943, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨10009, [(139, 1, 2)]⟩
  (.node ⟨9949, [(829, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨10273, [(107, 1, 2)]⟩
  (.node ⟨10193, [(7, 2, 2), (2, 4, 3)]⟩
  (.node ⟨10177, [(2, 6, 5), (53, 1, 2)]⟩
  (.node ⟨10069, [(839, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨10181, [(509, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨10243, [(569, 1, 2)]⟩
  (.node ⟨10211, [(1021, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨10357, [(863, 1, 2)]⟩
  (.node ⟨10333, [(41, 1, 2), (3, 2, 3)]⟩
  (.node ⟨10301, [(103, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨10343, [(5171, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨10433, [(163, 1, 2)]⟩
  (.node ⟨10369, [(2, 7, 11)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨10831, [(19, 2, 2)]⟩
  (.node ⟨10691, [(1069, 1, 2)]⟩
  (.node ⟨10613, [(379, 1, 2)]⟩
  (.node ⟨10601, [(53, 1, 2), (5, 2, 2)]⟩
  (.node ⟨10531, [(3, 4, 3), (13, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨10607, [(5303, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨10657, [(37, 1, 2), (2, 5, 5)]⟩
  (.node ⟨10639, [(197, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨10739, [(59, 1, 2), (13, 1, 2)]⟩
  (.node ⟨10711, [(17, 1, 2), (3, 2, 2)]⟩
  (.node ⟨10709, [(2677, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨10729, [(149, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨10789, [(31, 1, 2), (29, 1, 2)]⟩
  (.node ⟨10753, [(2, 9, 5)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨11251, [(5, 4, 7)]⟩
  (.node ⟨11057, [(691, 1, 2)]⟩
  (.node ⟨10909, [(101, 1, 2), (3, 3, 2)]⟩
  (.node ⟨10861, [(181, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨10993, [(229, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨11117, [(397, 1, 2)]⟩
  (.node ⟨11113, [(463, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨11369, [(7, 2, 2), (29, 1, 2)]⟩
  (.node ⟨11311, [(29, 1, 2), (13, 1, 2)]⟩
  (.node ⟨11273, [(1409, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨11351, [(227, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨11393, [(2, 7, 3)]⟩
  (.node ⟨11383, [(271, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes24 : Table :=
  (.node ⟨9001, [(5, 3, 2)]⟩
  (.node ⟨8669, [(197, 1, 2)]⟩
  (.node ⟨8461, [(47, 1, 2), (3, 2, 2)]⟩
  (.node ⟨8369, [(523, 1, 2)]⟩
  (.node ⟨8329, [(347, 1, 2)]⟩
  (.node ⟨8317, [(3, 3, 3), (11, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨8353, [(2, 5, 5), (29, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨8389, [(233, 1, 2)]⟩
  (.node ⟨8377, [(349, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨8539, [(1423, 1, 2)]⟩
  (.node ⟨8521, [(71, 1, 2), (2, 3, 11)]⟩
  (.node ⟨8513, [(2, 6, 3), (19, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨8527, [(7, 2, 2), (29, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨8641, [(2, 6, 7), (3, 3, 2)]⟩
  (.node ⟨8573, [(2143, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨8849, [(79, 1, 2), (2, 4, 3)]⟩
  (.node ⟨8741, [(23, 1, 2), (19, 1, 2)]⟩
  (.node ⟨8693, [(53, 1, 2), (41, 1, 2)]⟩
  (.node ⟨8681, [(31, 1, 2), (2, 3, 3)]⟩
  .empty
  .empty)
  (.node ⟨8737, [(2, 5, 5), (13, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨8837, [(47, 2, 2)]⟩
  (.node ⟨8807, [(37, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨8941, [(149, 1, 2)]⟩
  (.node ⟨8893, [(19, 1, 2), (13, 1, 2)]⟩
  (.node ⟨8863, [(211, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨8929, [(2, 5, 11), (31, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨8969, [(59, 1, 2), (19, 1, 2)]⟩
  (.node ⟨8951, [(179, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨9337, [(389, 1, 2)]⟩
  (.node ⟨9173, [(2293, 1, 2)]⟩
  (.node ⟨9127, [(13, 2, 2)]⟩
  (.node ⟨9041, [(113, 1, 2)]⟩
  (.node ⟨9029, [(61, 1, 2), (37, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨9109, [(23, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨9157, [(109, 1, 2)]⟩
  (.node ⟨9151, [(61, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨9241, [(11, 1, 2), (2, 3, 13), (7, 1, 2)]⟩
  (.node ⟨9209, [(1151, 1, 2)]⟩
  (.node ⟨9181, [(3, 3, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨9221, [(461, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨9281, [(2, 6, 3), (29, 1, 2)]⟩
  (.node ⟨9257, [(89, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨9521, [(17, 1, 2), (2, 4, 3)]⟩
  (.node ⟨9437, [(337, 1, 2)]⟩
  (.node ⟨9377, [(293, 1, 2)]⟩
  (.node ⟨9371, [(937, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨9433, [(131, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨9479, [(677, 1, 2)]⟩
  (.node ⟨9473, [(2, 8, 3)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨9643, [(1607, 1, 2)]⟩
  (.node ⟨9619, [(229, 1, 2)]⟩
  (.node ⟨9601, [(2, 7, 13)]⟩
  .empty
  .empty)
  (.node ⟨9631, [(107, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨9697, [(101, 1, 2)]⟩
  (.node ⟨9689, [(173, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes23 : Table := .node ⟨9721, [(3, 5, 3)]⟩ primes24 primes25

def primes22 : Table :=
  (.node ⟨7673, [(137, 1, 2)]⟩
  (.node ⟨7331, [(733, 1, 2)]⟩
  (.node ⟨7151, [(5, 2, 2), (13, 1, 2)]⟩
  (.node ⟨7069, [(31, 1, 2), (19, 1, 2)]⟩
  (.node ⟨6997, [(53, 1, 2), (11, 1, 2)]⟩
  (.node ⟨6983, [(3491, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨7043, [(503, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨7121, [(89, 1, 2)]⟩
  (.node ⟨7079, [(3539, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨7297, [(2, 7, 5)]⟩
  (.node ⟨7237, [(67, 1, 2), (3, 3, 2)]⟩
  (.node ⟨7177, [(23, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨7243, [(71, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨7309, [(29, 1, 2), (3, 2, 2)]⟩
  (.node ⟨7307, [(281, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨7481, [(17, 1, 2), (11, 1, 2)]⟩
  (.node ⟨7411, [(19, 1, 2), (13, 1, 2)]⟩
  (.node ⟨7369, [(307, 1, 2)]⟩
  (.node ⟨7349, [(167, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨7393, [(2, 5, 5), (11, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨7459, [(113, 1, 2)]⟩
  (.node ⟨7457, [(233, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨7591, [(23, 1, 2), (11, 1, 2)]⟩
  (.node ⟨7547, [(7, 3, 2)]⟩
  (.node ⟨7537, [(157, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨7573, [(631, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨7649, [(239, 1, 2)]⟩
  (.node ⟨7643, [(3821, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨8053, [(61, 1, 2), (11, 1, 2)]⟩
  (.node ⟨7841, [(7, 2, 2), (2, 5, 3)]⟩
  (.node ⟨7759, [(431, 1, 2)]⟩
  (.node ⟨7703, [(3851, 1, 2)]⟩
  (.node ⟨7699, [(1283, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨7753, [(19, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨7829, [(103, 1, 2)]⟩
  (.node ⟨7789, [(59, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨7937, [(2, 8, 3)]⟩
  (.node ⟨7927, [(1321, 1, 2)]⟩
  (.node ⟨7867, [(23, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨7933, [(661, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨7963, [(1327, 1, 2)]⟩
  (.node ⟨7951, [(53, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨8147, [(4073, 1, 2)]⟩
  (.node ⟨8101, [(3, 4, 3), (5, 2, 2)]⟩
  (.node ⟨8081, [(101, 1, 2)]⟩
  (.node ⟨8069, [(2017, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨8089, [(337, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨8117, [(2029, 1, 2)]⟩
  (.node ⟨8111, [(811, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨8243, [(317, 1, 2)]⟩
  (.node ⟨8179, [(47, 1, 2), (29, 1, 2)]⟩
  (.node ⟨8167, [(1361, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨8209, [(3, 3, 2), (19, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨8287, [(1381, 1, 2)]⟩
  (.node ⟨8273, [(47, 1, 2), (2, 4, 3)]⟩
  .empty
  .empty)
  .empty)))))

def primes21 : Table :=
  (.node ⟨6577, [(137, 1, 2)]⟩
  (.node ⟨6329, [(113, 1, 2)]⟩
  (.node ⟨6247, [(347, 1, 2)]⟩
  (.node ⟨6211, [(3, 3, 2), (23, 1, 2)]⟩
  (.node ⟨6163, [(79, 1, 2)]⟩
  (.node ⟨6151, [(41, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨6173, [(1543, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨6229, [(173, 1, 2)]⟩
  (.node ⟨6217, [(37, 1, 2), (2, 3, 5)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨6287, [(449, 1, 2)]⟩
  (.node ⟨6269, [(1567, 1, 2)]⟩
  (.node ⟨6257, [(23, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨6277, [(523, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨6323, [(109, 1, 2)]⟩
  (.node ⟨6299, [(67, 1, 2), (47, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨6449, [(31, 1, 2), (2, 4, 3)]⟩
  (.node ⟨6367, [(1061, 1, 2)]⟩
  (.node ⟨6353, [(397, 1, 2)]⟩
  (.node ⟨6343, [(151, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨6361, [(53, 1, 2), (2, 3, 7)]⟩
  .empty
  .empty))
  (.node ⟨6421, [(107, 1, 2)]⟩
  (.node ⟨6397, [(41, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨6491, [(59, 1, 2), (11, 1, 2)]⟩
  (.node ⟨6473, [(809, 1, 2)]⟩
  (.node ⟨6469, [(7, 2, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨6481, [(3, 4, 2)]⟩
  .empty
  .empty))
  (.node ⟨6553, [(13, 1, 2), (3, 2, 2)]⟩
  (.node ⟨6529, [(2, 7, 7)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨6737, [(421, 1, 2)]⟩
  (.node ⟨6679, [(53, 1, 2), (3, 2, 3)]⟩
  (.node ⟨6653, [(1663, 1, 2)]⟩
  (.node ⟨6619, [(1103, 1, 2)]⟩
  (.node ⟨6581, [(47, 1, 2), (7, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨6637, [(79, 1, 2), (7, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨6673, [(139, 1, 2)]⟩
  (.node ⟨6661, [(37, 1, 2), (3, 2, 3)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨6709, [(43, 1, 2), (13, 1, 2)]⟩
  (.node ⟨6691, [(223, 1, 2)]⟩
  (.node ⟨6689, [(2, 5, 3), (19, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨6701, [(67, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨6733, [(17, 1, 2), (11, 1, 2)]⟩
  (.node ⟨6719, [(3359, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨6899, [(3449, 1, 2)]⟩
  (.node ⟨6833, [(61, 1, 2), (2, 4, 3)]⟩
  (.node ⟨6793, [(283, 1, 2)]⟩
  (.node ⟨6763, [(7, 2, 2), (23, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨6827, [(3413, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨6869, [(101, 1, 2)]⟩
  (.node ⟨6841, [(19, 1, 2), (3, 2, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨6959, [(71, 1, 2), (7, 2, 3)]⟩
  (.node ⟨6911, [(691, 1, 2)]⟩
  (.node ⟨6907, [(1151, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨6949, [(193, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨6967, [(3, 4, 5), (43, 1, 2)]⟩
  (.node ⟨6961, [(29, 1, 2), (2, 4, 7)]⟩
  .empty
  .empty)
  .empty)))))

def primes20 : Table := .node ⟨6977, [(109, 1, 2)]⟩ primes21 primes22

def primes19 : Table := .node ⟨8297, [(61, 1, 2), (17, 1, 2)]⟩ primes20 primes23

def primes18 : Table := .node ⟨11423, [(5711, 1, 2)]⟩ primes19 primes26

def primes17 : Table :=
  (.node ⟨5581, [(31, 1, 2), (3, 2, 3)]⟩
  (.node ⟨5281, [(2, 5, 7), (11, 1, 2)]⟩
  (.node ⟨5189, [(1297, 1, 2)]⟩
  (.node ⟨5113, [(71, 1, 2), (3, 2, 11)]⟩
  (.node ⟨5081, [(127, 1, 2)]⟩
  (.node ⟨5077, [(47, 1, 2), (3, 3, 2)]⟩
  .empty
  .empty)
  (.node ⟨5107, [(37, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨5179, [(863, 1, 2)]⟩
  (.node ⟨5171, [(47, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨5233, [(109, 1, 2)]⟩
  (.node ⟨5227, [(67, 1, 2), (13, 1, 2)]⟩
  (.node ⟨5209, [(31, 1, 2), (2, 3, 11)]⟩
  .empty
  .empty)
  (.node ⟨5231, [(523, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨5273, [(659, 1, 2)]⟩
  (.node ⟨5237, [(17, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨5471, [(547, 1, 2)]⟩
  (.node ⟨5431, [(181, 1, 2)]⟩
  (.node ⟨5347, [(3, 5, 3)]⟩
  (.node ⟨5303, [(241, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨5407, [(53, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨5449, [(227, 1, 2)]⟩
  (.node ⟨5441, [(2, 6, 3), (17, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨5557, [(463, 1, 2)]⟩
  (.node ⟨5507, [(2753, 1, 2)]⟩
  (.node ⟨5501, [(5, 3, 2)]⟩
  .empty
  .empty)
  (.node ⟨5521, [(23, 1, 2), (2, 4, 7)]⟩
  .empty
  .empty))
  (.node ⟨5573, [(199, 1, 2)]⟩
  (.node ⟨5569, [(2, 6, 13), (29, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨5869, [(163, 1, 2)]⟩
  (.node ⟨5737, [(239, 1, 2)]⟩
  (.node ⟨5701, [(5, 2, 2), (19, 1, 2)]⟩
  (.node ⟨5653, [(157, 1, 2)]⟩
  (.node ⟨5591, [(43, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨5657, [(101, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨5717, [(1429, 1, 2)]⟩
  (.node ⟨5711, [(571, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨5843, [(127, 1, 2)]⟩
  (.node ⟨5749, [(479, 1, 2)]⟩
  (.node ⟨5741, [(41, 1, 2), (7, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨5801, [(29, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨5867, [(419, 1, 2)]⟩
  (.node ⟨5857, [(61, 1, 2), (2, 5, 5)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨6043, [(53, 1, 2), (19, 1, 3)]⟩
  (.node ⟨5939, [(2969, 1, 2)]⟩
  (.node ⟨5897, [(67, 1, 2), (11, 1, 2)]⟩
  (.node ⟨5881, [(7, 2, 2), (2, 3, 11)]⟩
  .empty
  .empty)
  (.node ⟨5903, [(227, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨6037, [(503, 1, 2)]⟩
  (.node ⟨5953, [(2, 6, 5), (31, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨6089, [(761, 1, 2)]⟩
  (.node ⟨6079, [(1013, 1, 2)]⟩
  (.node ⟨6073, [(23, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  .empty)
  (.node ⟨6113, [(191, 1, 2)]⟩
  (.node ⟨6101, [(61, 1, 2), (5, 2, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes16 : Table :=
  (.node ⟨4637, [(61, 1, 2), (19, 1, 2)]⟩
  (.node ⟨4349, [(1087, 1, 2)]⟩
  (.node ⟨4253, [(1063, 1, 2)]⟩
  (.node ⟨4231, [(47, 1, 2), (3, 2, 2)]⟩
  (.node ⟨4219, [(37, 1, 2), (19, 1, 2)]⟩
  (.node ⟨4211, [(421, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨4229, [(151, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4243, [(101, 1, 2)]⟩
  (.node ⟨4241, [(53, 1, 2), (2, 4, 3)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨4297, [(179, 1, 2)]⟩
  (.node ⟨4273, [(89, 1, 2)]⟩
  (.node ⟨4271, [(61, 1, 2), (7, 1, 3)]⟩
  .empty
  .empty)
  (.node ⟨4289, [(67, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4339, [(241, 1, 2)]⟩
  (.node ⟨4337, [(271, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨4481, [(2, 7, 3)]⟩
  (.node ⟨4441, [(37, 1, 2), (2, 3, 7)]⟩
  (.node ⟨4391, [(439, 1, 2)]⟩
  (.node ⟨4357, [(11, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨4409, [(29, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4463, [(97, 1, 2)]⟩
  (.node ⟨4457, [(557, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨4561, [(19, 1, 2), (2, 4, 11)]⟩
  (.node ⟨4513, [(47, 1, 2), (2, 5, 5)]⟩
  (.node ⟨4493, [(1123, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨4519, [(251, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4621, [(11, 1, 2), (7, 1, 2)]⟩
  (.node ⟨4591, [(3, 3, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨4861, [(3, 5, 2)]⟩
  (.node ⟨4729, [(197, 1, 2)]⟩
  (.node ⟨4703, [(2351, 1, 2)]⟩
  (.node ⟨4657, [(97, 1, 2)]⟩
  (.node ⟨4649, [(83, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨4673, [(73, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4723, [(787, 1, 2)]⟩
  (.node ⟨4721, [(59, 1, 2), (2, 4, 3)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨4801, [(2, 6, 7), (5, 2, 2)]⟩
  (.node ⟨4759, [(61, 1, 2), (13, 1, 2)]⟩
  (.node ⟨4751, [(5, 3, 3)]⟩
  .empty
  .empty)
  (.node ⟨4793, [(599, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4831, [(23, 1, 2), (7, 1, 2)]⟩
  (.node ⟨4817, [(43, 1, 2), (2, 4, 3)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨4973, [(113, 1, 2)]⟩
  (.node ⟨4943, [(353, 1, 2)]⟩
  (.node ⟨4933, [(137, 1, 2)]⟩
  (.node ⟨4919, [(2459, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨4937, [(617, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4969, [(3, 3, 2), (23, 1, 2)]⟩
  (.node ⟨4967, [(191, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨5009, [(313, 1, 2)]⟩
  (.node ⟨4999, [(7, 2, 3), (17, 1, 2)]⟩
  (.node ⟨4993, [(2, 7, 5)]⟩
  .empty
  .empty)
  (.node ⟨5003, [(61, 1, 2), (41, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨5023, [(3, 4, 2)]⟩
  (.node ⟨5011, [(167, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes15 : Table := .node ⟨5059, [(281, 1, 2)]⟩ primes16 primes17

def primes14 : Table :=
  (.node ⟨3851, [(5, 2, 2), (11, 1, 2)]⟩
  (.node ⟨3701, [(37, 1, 2), (5, 2, 2)]⟩
  (.node ⟨3623, [(1811, 1, 2)]⟩
  (.node ⟨3593, [(449, 1, 2)]⟩
  (.node ⟨3581, [(179, 1, 2)]⟩
  (.node ⟨3559, [(593, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3583, [(199, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3617, [(113, 1, 2)]⟩
  (.node ⟨3607, [(601, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨3677, [(919, 1, 2)]⟩
  (.node ⟨3637, [(101, 1, 2)]⟩
  (.node ⟨3631, [(11, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨3673, [(3, 3, 2), (17, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3697, [(2, 4, 5), (11, 1, 2)]⟩
  (.node ⟨3691, [(41, 1, 2), (3, 2, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨3779, [(1889, 1, 2)]⟩
  (.node ⟨3739, [(89, 1, 2)]⟩
  (.node ⟨3719, [(13, 2, 2)]⟩
  (.node ⟨3709, [(103, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3733, [(311, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3769, [(157, 1, 2)]⟩
  (.node ⟨3761, [(47, 1, 2), (2, 4, 3)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨3823, [(7, 2, 2), (13, 1, 2)]⟩
  (.node ⟨3797, [(73, 1, 2)]⟩
  (.node ⟨3793, [(79, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3821, [(191, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3847, [(641, 1, 2)]⟩
  (.node ⟨3833, [(479, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨4007, [(2003, 1, 2)]⟩
  (.node ⟨3917, [(89, 1, 2)]⟩
  (.node ⟨3889, [(3, 5, 5)]⟩
  (.node ⟨3877, [(19, 1, 2), (17, 1, 2)]⟩
  (.node ⟨3853, [(107, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3881, [(97, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3911, [(23, 1, 2), (17, 1, 2)]⟩
  (.node ⟨3907, [(31, 1, 2), (3, 2, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨3947, [(1973, 1, 2)]⟩
  (.node ⟨3931, [(131, 1, 2)]⟩
  (.node ⟨3923, [(53, 1, 2), (37, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3943, [(73, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨4001, [(5, 3, 2)]⟩
  (.node ⟨3967, [(661, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨4093, [(31, 1, 2), (11, 1, 2)]⟩
  (.node ⟨4057, [(13, 2, 2)]⟩
  (.node ⟨4027, [(61, 1, 2), (11, 1, 2)]⟩
  (.node ⟨4021, [(67, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨4049, [(23, 1, 2), (2, 4, 3)]⟩
  .empty
  .empty))
  (.node ⟨4079, [(2039, 1, 2)]⟩
  (.node ⟨4073, [(509, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨4133, [(1033, 1, 2)]⟩
  (.node ⟨4127, [(2063, 1, 2)]⟩
  (.node ⟨4099, [(683, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨4129, [(43, 1, 2), (2, 5, 7)]⟩
  .empty
  .empty))
  (.node ⟨4177, [(29, 1, 2), (2, 4, 5)]⟩
  (.node ⟨4153, [(173, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes13 : Table :=
  (.node ⟨3299, [(97, 1, 2)]⟩
  (.node ⟨3089, [(193, 1, 2)]⟩
  (.node ⟨3037, [(23, 1, 2), (11, 1, 2)]⟩
  (.node ⟨3001, [(5, 3, 2)]⟩
  (.node ⟨2957, [(739, 1, 2)]⟩
  (.node ⟨2953, [(41, 1, 2), (3, 2, 3)]⟩
  .empty
  .empty)
  (.node ⟨2969, [(53, 1, 2), (2, 3, 3)]⟩
  .empty
  .empty))
  (.node ⟨3019, [(503, 1, 2)]⟩
  (.node ⟨3011, [(43, 1, 2), (7, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨3067, [(73, 1, 2)]⟩
  (.node ⟨3049, [(127, 1, 2)]⟩
  (.node ⟨3041, [(2, 5, 3), (19, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3061, [(17, 1, 2), (3, 2, 3)]⟩
  .empty
  .empty))
  (.node ⟨3083, [(67, 1, 2)]⟩
  (.node ⟨3079, [(3, 4, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨3187, [(59, 1, 2)]⟩
  (.node ⟨3163, [(31, 1, 2), (17, 1, 2)]⟩
  (.node ⟨3121, [(2, 4, 7), (13, 1, 2)]⟩
  (.node ⟨3109, [(37, 1, 2), (7, 1, 3)]⟩
  .empty
  .empty)
  (.node ⟨3137, [(2, 6, 3)]⟩
  .empty
  .empty))
  (.node ⟨3181, [(53, 1, 2), (5, 1, 2)]⟩
  (.node ⟨3169, [(2, 5, 7), (11, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨3253, [(271, 1, 2)]⟩
  (.node ⟨3217, [(67, 1, 2)]⟩
  (.node ⟨3209, [(401, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3251, [(5, 3, 3)]⟩
  .empty
  .empty))
  (.node ⟨3259, [(181, 1, 2)]⟩
  (.node ⟨3257, [(37, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨3413, [(853, 1, 2)]⟩
  (.node ⟨3331, [(37, 1, 2), (3, 2, 3)]⟩
  (.node ⟨3319, [(79, 1, 2)]⟩
  (.node ⟨3307, [(29, 1, 2), (19, 1, 2)]⟩
  (.node ⟨3301, [(5, 2, 3), (11, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3313, [(23, 1, 2), (2, 4, 5)]⟩
  .empty
  .empty))
  (.node ⟨3329, [(2, 8, 3)]⟩
  (.node ⟨3323, [(151, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨3361, [(2, 5, 11), (7, 1, 2)]⟩
  (.node ⟨3347, [(239, 1, 2)]⟩
  (.node ⟨3343, [(557, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3359, [(73, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨3389, [(11, 2, 2)]⟩
  (.node ⟨3373, [(281, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨3491, [(349, 1, 2)]⟩
  (.node ⟨3461, [(173, 1, 2)]⟩
  (.node ⟨3449, [(431, 1, 2)]⟩
  (.node ⟨3433, [(13, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3457, [(2, 7, 5)]⟩
  .empty
  .empty))
  (.node ⟨3469, [(17, 2, 2)]⟩
  (.node ⟨3463, [(577, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨3533, [(883, 1, 2)]⟩
  (.node ⟨3517, [(293, 1, 2)]⟩
  (.node ⟨3499, [(53, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨3529, [(7, 2, 2), (3, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨3541, [(59, 1, 2), (5, 1, 3)]⟩
  (.node ⟨3539, [(61, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes12 : Table := .node ⟨3557, [(127, 1, 2)]⟩ primes13 primes14

def primes11 : Table := .node ⟨4201, [(5, 2, 2), (2, 3, 11)]⟩ primes12 primes15

def primes10 : Table :=
  (.node ⟨2677, [(223, 1, 2)]⟩
  (.node ⟨2543, [(41, 1, 2), (31, 1, 2)]⟩
  (.node ⟨2459, [(1229, 1, 2)]⟩
  (.node ⟨2437, [(29, 1, 2), (7, 1, 2)]⟩
  (.node ⟨2417, [(151, 1, 2)]⟩
  (.node ⟨2411, [(241, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2423, [(173, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2447, [(1223, 1, 2)]⟩
  (.node ⟨2441, [(61, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2521, [(3, 2, 2), (2, 3, 11)]⟩
  (.node ⟨2473, [(103, 1, 2)]⟩
  (.node ⟨2467, [(137, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2477, [(619, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2539, [(47, 1, 2), (3, 3, 2)]⟩
  (.node ⟨2531, [(23, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨2617, [(109, 1, 2)]⟩
  (.node ⟨2591, [(37, 1, 2), (7, 1, 2)]⟩
  (.node ⟨2551, [(5, 2, 2), (17, 1, 2)]⟩
  (.node ⟨2549, [(7, 2, 2), (13, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2557, [(71, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2609, [(163, 1, 2)]⟩
  (.node ⟨2593, [(3, 4, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2657, [(83, 1, 2)]⟩
  (.node ⟨2633, [(47, 1, 2), (2, 3, 3)]⟩
  (.node ⟨2621, [(131, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2647, [(7, 2, 2), (3, 3, 2)]⟩
  .empty
  .empty))
  (.node ⟨2671, [(89, 1, 2)]⟩
  (.node ⟨2659, [(443, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨2797, [(233, 1, 2)]⟩
  (.node ⟨2729, [(31, 1, 2), (11, 1, 2)]⟩
  (.node ⟨2699, [(71, 1, 2)]⟩
  (.node ⟨2689, [(2, 7, 13)]⟩
  (.node ⟨2683, [(149, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2693, [(673, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2719, [(151, 1, 2)]⟩
  (.node ⟨2711, [(271, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2777, [(347, 1, 2)]⟩
  (.node ⟨2753, [(2, 6, 3)]⟩
  (.node ⟨2741, [(137, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2767, [(461, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2791, [(31, 1, 2), (3, 2, 3)]⟩
  (.node ⟨2789, [(41, 1, 2), (17, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨2879, [(1439, 1, 2)]⟩
  (.node ⟨2843, [(7, 2, 2), (29, 1, 2)]⟩
  (.node ⟨2819, [(1409, 1, 2)]⟩
  (.node ⟨2801, [(5, 2, 2), (2, 4, 3)]⟩
  .empty
  .empty)
  (.node ⟨2833, [(59, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2857, [(17, 1, 2), (2, 3, 5)]⟩
  (.node ⟨2851, [(5, 2, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2909, [(727, 1, 2)]⟩
  (.node ⟨2897, [(181, 1, 2)]⟩
  (.node ⟨2887, [(37, 1, 2), (13, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2903, [(1451, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2927, [(19, 1, 2), (11, 1, 2)]⟩
  (.node ⟨2917, [(3, 6, 3)]⟩
  .empty
  .empty)
  .empty)))))

def primes9 : Table :=
  (.node ⟨2153, [(269, 1, 2)]⟩
  (.node ⟨2029, [(13, 2, 2)]⟩
  (.node ⟨1987, [(331, 1, 2)]⟩
  (.node ⟨1949, [(487, 1, 2)]⟩
  (.node ⟨1931, [(193, 1, 2)]⟩
  (.node ⟨1913, [(239, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1933, [(23, 1, 2), (7, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1973, [(29, 1, 2), (17, 1, 2)]⟩
  (.node ⟨1951, [(5, 2, 2), (13, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2011, [(67, 1, 2)]⟩
  (.node ⟨1999, [(37, 1, 2), (3, 3, 3)]⟩
  (.node ⟨1993, [(83, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2003, [(13, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2027, [(1013, 1, 2)]⟩
  (.node ⟨2017, [(2, 5, 5), (3, 2, 3)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨2089, [(29, 1, 2), (3, 2, 3)]⟩
  (.node ⟨2069, [(47, 1, 2)]⟩
  (.node ⟨2053, [(3, 3, 2), (19, 1, 2)]⟩
  (.node ⟨2039, [(1019, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2063, [(1031, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2087, [(149, 1, 2)]⟩
  (.node ⟨2081, [(2, 5, 3), (13, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2137, [(89, 1, 2)]⟩
  (.node ⟨2129, [(19, 1, 2), (2, 4, 3)]⟩
  (.node ⟨2113, [(2, 6, 5)]⟩
  .empty
  .empty)
  (.node ⟨2131, [(71, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2143, [(17, 1, 2), (3, 2, 3)]⟩
  (.node ⟨2141, [(107, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨2287, [(127, 1, 2)]⟩
  (.node ⟨2237, [(43, 1, 2), (13, 1, 2)]⟩
  (.node ⟨2207, [(1103, 1, 2)]⟩
  (.node ⟨2179, [(11, 2, 2)]⟩
  (.node ⟨2161, [(3, 3, 2), (2, 4, 7)]⟩
  .empty
  .empty)
  (.node ⟨2203, [(367, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2221, [(37, 1, 2), (5, 1, 2)]⟩
  (.node ⟨2213, [(79, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2269, [(3, 4, 2)]⟩
  (.node ⟨2251, [(5, 3, 2)]⟩
  (.node ⟨2239, [(373, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2267, [(103, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2281, [(19, 1, 2), (2, 3, 7)]⟩
  (.node ⟨2273, [(71, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨2351, [(47, 1, 2), (5, 2, 3)]⟩
  (.node ⟨2333, [(53, 1, 2)]⟩
  (.node ⟨2297, [(41, 1, 2), (2, 3, 3)]⟩
  (.node ⟨2293, [(191, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2311, [(11, 1, 2), (7, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2347, [(23, 1, 2), (17, 1, 2)]⟩
  (.node ⟨2339, [(167, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨2383, [(397, 1, 2)]⟩
  (.node ⟨2377, [(3, 3, 2), (11, 1, 2)]⟩
  (.node ⟨2357, [(31, 1, 2), (19, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨2381, [(17, 1, 2), (7, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨2393, [(23, 1, 2), (13, 1, 2)]⟩
  (.node ⟨2389, [(199, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes8 : Table := .node ⟨2399, [(109, 1, 2)]⟩ primes9 primes10

def primes7 : Table :=
  (.node ⟨1657, [(23, 1, 2), (3, 2, 3)]⟩
  (.node ⟨1553, [(97, 1, 2)]⟩
  (.node ⟨1493, [(373, 1, 2)]⟩
  (.node ⟨1481, [(37, 1, 2), (2, 3, 3)]⟩
  (.node ⟨1459, [(3, 6, 3)]⟩
  (.node ⟨1453, [(11, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨1471, [(7, 2, 2)]⟩
  .empty
  .empty))
  (.node ⟨1489, [(31, 1, 2), (2, 4, 7)]⟩
  (.node ⟨1487, [(743, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1531, [(17, 1, 2), (3, 2, 2)]⟩
  (.node ⟨1511, [(151, 1, 2)]⟩
  (.node ⟨1499, [(107, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1523, [(761, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1549, [(43, 1, 2)]⟩
  (.node ⟨1543, [(257, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨1607, [(73, 1, 2)]⟩
  (.node ⟨1579, [(263, 1, 2)]⟩
  (.node ⟨1567, [(29, 1, 2), (3, 3, 2)]⟩
  (.node ⟨1559, [(41, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1571, [(157, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1601, [(2, 6, 3)]⟩
  (.node ⟨1597, [(19, 1, 2), (7, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1621, [(3, 4, 2)]⟩
  (.node ⟨1613, [(31, 1, 3), (13, 1, 2)]⟩
  (.node ⟨1609, [(67, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1619, [(809, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1637, [(409, 1, 2)]⟩
  (.node ⟨1627, [(271, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨1787, [(47, 1, 2)]⟩
  (.node ⟨1733, [(433, 1, 2)]⟩
  (.node ⟨1697, [(53, 1, 2)]⟩
  (.node ⟨1667, [(7, 2, 2)]⟩
  (.node ⟨1663, [(277, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1669, [(139, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1723, [(41, 1, 2), (7, 1, 2)]⟩
  (.node ⟨1721, [(43, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1759, [(293, 1, 2)]⟩
  (.node ⟨1747, [(97, 1, 2)]⟩
  (.node ⟨1741, [(29, 1, 2), (5, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1753, [(73, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1783, [(3, 4, 2)]⟩
  (.node ⟨1777, [(37, 1, 2), (2, 4, 5)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨1867, [(311, 1, 2)]⟩
  (.node ⟨1823, [(911, 1, 2)]⟩
  (.node ⟨1801, [(5, 2, 2), (3, 2, 3)]⟩
  (.node ⟨1789, [(149, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1811, [(181, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1861, [(31, 1, 2), (5, 1, 2)]⟩
  (.node ⟨1831, [(61, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1879, [(313, 1, 2)]⟩
  (.node ⟨1873, [(2, 4, 5), (13, 1, 2)]⟩
  (.node ⟨1871, [(17, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1877, [(67, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1901, [(5, 2, 2), (19, 1, 2)]⟩
  (.node ⟨1889, [(59, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes6 : Table :=
  (.node ⟨1223, [(47, 1, 2)]⟩
  (.node ⟨1109, [(277, 1, 2)]⟩
  (.node ⟨1063, [(59, 1, 2)]⟩
  (.node ⟨1049, [(131, 1, 2)]⟩
  (.node ⟨1033, [(43, 1, 2)]⟩
  (.node ⟨1031, [(103, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1039, [(173, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1061, [(53, 1, 2)]⟩
  (.node ⟨1051, [(5, 2, 2), (7, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1093, [(13, 1, 2), (7, 1, 2)]⟩
  (.node ⟨1087, [(181, 1, 2)]⟩
  (.node ⟨1069, [(89, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1091, [(109, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1103, [(29, 1, 2), (19, 1, 3)]⟩
  (.node ⟨1097, [(137, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨1171, [(13, 1, 2), (3, 2, 2)]⟩
  (.node ⟨1151, [(5, 2, 2), (23, 1, 2)]⟩
  (.node ⟨1123, [(17, 1, 2), (11, 1, 2)]⟩
  (.node ⟨1117, [(31, 1, 2), (3, 2, 2)]⟩
  .empty
  .empty)
  (.node ⟨1129, [(47, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1163, [(83, 1, 2)]⟩
  (.node ⟨1153, [(2, 7, 5)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1201, [(5, 2, 2), (2, 4, 11)]⟩
  (.node ⟨1187, [(593, 1, 2)]⟩
  (.node ⟨1181, [(59, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1193, [(149, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1217, [(2, 6, 3)]⟩
  (.node ⟨1213, [(101, 1, 2)]⟩
  .empty
  .empty)
  .empty))))
  (.node ⟨1319, [(659, 1, 2)]⟩
  (.node ⟨1283, [(641, 1, 2)]⟩
  (.node ⟨1249, [(2, 5, 7), (13, 1, 2)]⟩
  (.node ⟨1231, [(41, 1, 2)]⟩
  (.node ⟨1229, [(307, 1, 2)]⟩
  .empty
  .empty)
  (.node ⟨1237, [(103, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1279, [(71, 1, 2)]⟩
  (.node ⟨1277, [(29, 1, 2), (11, 1, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1301, [(5, 2, 2), (13, 1, 2)]⟩
  (.node ⟨1291, [(43, 1, 2)]⟩
  (.node ⟨1289, [(23, 1, 2), (2, 3, 3)]⟩
  .empty
  .empty)
  (.node ⟨1297, [(3, 4, 2)]⟩
  .empty
  .empty))
  (.node ⟨1307, [(653, 1, 2)]⟩
  (.node ⟨1303, [(31, 1, 2), (7, 1, 2)]⟩
  .empty
  .empty)
  .empty)))
  (.node ⟨1399, [(233, 1, 2)]⟩
  (.node ⟨1367, [(683, 1, 2)]⟩
  (.node ⟨1327, [(17, 1, 2), (13, 1, 2)]⟩
  (.node ⟨1321, [(11, 1, 3), (2, 3, 7)]⟩
  .empty
  .empty)
  (.node ⟨1361, [(17, 1, 2), (2, 4, 3)]⟩
  .empty
  .empty))
  (.node ⟨1381, [(23, 1, 2), (5, 1, 2)]⟩
  (.node ⟨1373, [(7, 3, 2)]⟩
  .empty
  .empty)
  .empty))
  (.node ⟨1429, [(17, 1, 3), (7, 1, 2)]⟩
  (.node ⟨1423, [(79, 1, 2)]⟩
  (.node ⟨1409, [(2, 7, 3)]⟩
  .empty
  .empty)
  (.node ⟨1427, [(31, 1, 2), (23, 1, 2)]⟩
  .empty
  .empty))
  (.node ⟨1439, [(719, 1, 2)]⟩
  (.node ⟨1433, [(179, 1, 2)]⟩
  .empty
  .empty)
  .empty)))))

def primes5 : Table := .node ⟨1451, [(29, 1, 2), (5, 2, 2)]⟩ primes6 primes7

def primes4 : Table := .node ⟨1907, [(953, 1, 2)]⟩ primes5 primes8

def primes3 : Table := .node ⟨2939, [(113, 1, 2)]⟩ primes4 primes11

def primes2 : Table := .node ⟨6143, [(83, 1, 2)]⟩ primes3 primes18

def primes1 : Table := .node ⟨23473, [(163, 1, 2)]⟩ primes2 primes33

def primes0 : Table := .node ⟨1073791, [(97, 1, 2), (41, 1, 2)]⟩ primes1 primes64

def censusMarked : ℕ → Bool := marked primes0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes6_valid : primes6.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes7_valid : primes7.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes5_valid : primes5.valid censusMarked = true :=
  valid_node (by decide +kernel) primes6_valid primes7_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes9_valid : primes9.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes10_valid : primes10.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes8_valid : primes8.valid censusMarked = true :=
  valid_node (by decide +kernel) primes9_valid primes10_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes4_valid : primes4.valid censusMarked = true :=
  valid_node (by decide +kernel) primes5_valid primes8_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes13_valid : primes13.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes14_valid : primes14.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes12_valid : primes12.valid censusMarked = true :=
  valid_node (by decide +kernel) primes13_valid primes14_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes16_valid : primes16.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes17_valid : primes17.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes15_valid : primes15.valid censusMarked = true :=
  valid_node (by decide +kernel) primes16_valid primes17_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes11_valid : primes11.valid censusMarked = true :=
  valid_node (by decide +kernel) primes12_valid primes15_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes3_valid : primes3.valid censusMarked = true :=
  valid_node (by decide +kernel) primes4_valid primes11_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes21_valid : primes21.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes22_valid : primes22.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes20_valid : primes20.valid censusMarked = true :=
  valid_node (by decide +kernel) primes21_valid primes22_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes24_valid : primes24.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes25_valid : primes25.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes23_valid : primes23.valid censusMarked = true :=
  valid_node (by decide +kernel) primes24_valid primes25_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes19_valid : primes19.valid censusMarked = true :=
  valid_node (by decide +kernel) primes20_valid primes23_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes28_valid : primes28.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes29_valid : primes29.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes27_valid : primes27.valid censusMarked = true :=
  valid_node (by decide +kernel) primes28_valid primes29_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes31_valid : primes31.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes32_valid : primes32.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes30_valid : primes30.valid censusMarked = true :=
  valid_node (by decide +kernel) primes31_valid primes32_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes26_valid : primes26.valid censusMarked = true :=
  valid_node (by decide +kernel) primes27_valid primes30_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes18_valid : primes18.valid censusMarked = true :=
  valid_node (by decide +kernel) primes19_valid primes26_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes2_valid : primes2.valid censusMarked = true :=
  valid_node (by decide +kernel) primes3_valid primes18_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes37_valid : primes37.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes38_valid : primes38.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes36_valid : primes36.valid censusMarked = true :=
  valid_node (by decide +kernel) primes37_valid primes38_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes40_valid : primes40.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes41_valid : primes41.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes39_valid : primes39.valid censusMarked = true :=
  valid_node (by decide +kernel) primes40_valid primes41_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes35_valid : primes35.valid censusMarked = true :=
  valid_node (by decide +kernel) primes36_valid primes39_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes44_valid : primes44.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes45_valid : primes45.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes43_valid : primes43.valid censusMarked = true :=
  valid_node (by decide +kernel) primes44_valid primes45_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes47_valid : primes47.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes48_valid : primes48.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes46_valid : primes46.valid censusMarked = true :=
  valid_node (by decide +kernel) primes47_valid primes48_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes42_valid : primes42.valid censusMarked = true :=
  valid_node (by decide +kernel) primes43_valid primes46_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes34_valid : primes34.valid censusMarked = true :=
  valid_node (by decide +kernel) primes35_valid primes42_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes52_valid : primes52.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes53_valid : primes53.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes51_valid : primes51.valid censusMarked = true :=
  valid_node (by decide +kernel) primes52_valid primes53_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes55_valid : primes55.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes56_valid : primes56.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes54_valid : primes54.valid censusMarked = true :=
  valid_node (by decide +kernel) primes55_valid primes56_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes50_valid : primes50.valid censusMarked = true :=
  valid_node (by decide +kernel) primes51_valid primes54_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes59_valid : primes59.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes60_valid : primes60.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes58_valid : primes58.valid censusMarked = true :=
  valid_node (by decide +kernel) primes59_valid primes60_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes62_valid : primes62.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes63_valid : primes63.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes61_valid : primes61.valid censusMarked = true :=
  valid_node (by decide +kernel) primes62_valid primes63_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes57_valid : primes57.valid censusMarked = true :=
  valid_node (by decide +kernel) primes58_valid primes61_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes49_valid : primes49.valid censusMarked = true :=
  valid_node (by decide +kernel) primes50_valid primes57_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes33_valid : primes33.valid censusMarked = true :=
  valid_node (by decide +kernel) primes34_valid primes49_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes1_valid : primes1.valid censusMarked = true :=
  valid_node (by decide +kernel) primes2_valid primes33_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes69_valid : primes69.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes70_valid : primes70.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes68_valid : primes68.valid censusMarked = true :=
  valid_node (by decide +kernel) primes69_valid primes70_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes72_valid : primes72.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes73_valid : primes73.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes71_valid : primes71.valid censusMarked = true :=
  valid_node (by decide +kernel) primes72_valid primes73_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes67_valid : primes67.valid censusMarked = true :=
  valid_node (by decide +kernel) primes68_valid primes71_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes76_valid : primes76.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes77_valid : primes77.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes75_valid : primes75.valid censusMarked = true :=
  valid_node (by decide +kernel) primes76_valid primes77_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes79_valid : primes79.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes80_valid : primes80.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes78_valid : primes78.valid censusMarked = true :=
  valid_node (by decide +kernel) primes79_valid primes80_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes74_valid : primes74.valid censusMarked = true :=
  valid_node (by decide +kernel) primes75_valid primes78_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes66_valid : primes66.valid censusMarked = true :=
  valid_node (by decide +kernel) primes67_valid primes74_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes84_valid : primes84.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes85_valid : primes85.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes83_valid : primes83.valid censusMarked = true :=
  valid_node (by decide +kernel) primes84_valid primes85_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes87_valid : primes87.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes88_valid : primes88.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes86_valid : primes86.valid censusMarked = true :=
  valid_node (by decide +kernel) primes87_valid primes88_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes82_valid : primes82.valid censusMarked = true :=
  valid_node (by decide +kernel) primes83_valid primes86_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes91_valid : primes91.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes92_valid : primes92.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes90_valid : primes90.valid censusMarked = true :=
  valid_node (by decide +kernel) primes91_valid primes92_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes94_valid : primes94.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes95_valid : primes95.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes93_valid : primes93.valid censusMarked = true :=
  valid_node (by decide +kernel) primes94_valid primes95_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes89_valid : primes89.valid censusMarked = true :=
  valid_node (by decide +kernel) primes90_valid primes93_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes81_valid : primes81.valid censusMarked = true :=
  valid_node (by decide +kernel) primes82_valid primes89_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes65_valid : primes65.valid censusMarked = true :=
  valid_node (by decide +kernel) primes66_valid primes81_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes100_valid : primes100.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes101_valid : primes101.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes99_valid : primes99.valid censusMarked = true :=
  valid_node (by decide +kernel) primes100_valid primes101_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes103_valid : primes103.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes104_valid : primes104.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes102_valid : primes102.valid censusMarked = true :=
  valid_node (by decide +kernel) primes103_valid primes104_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes98_valid : primes98.valid censusMarked = true :=
  valid_node (by decide +kernel) primes99_valid primes102_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes107_valid : primes107.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes108_valid : primes108.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes106_valid : primes106.valid censusMarked = true :=
  valid_node (by decide +kernel) primes107_valid primes108_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes110_valid : primes110.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes111_valid : primes111.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes109_valid : primes109.valid censusMarked = true :=
  valid_node (by decide +kernel) primes110_valid primes111_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes105_valid : primes105.valid censusMarked = true :=
  valid_node (by decide +kernel) primes106_valid primes109_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes97_valid : primes97.valid censusMarked = true :=
  valid_node (by decide +kernel) primes98_valid primes105_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes115_valid : primes115.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes116_valid : primes116.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes114_valid : primes114.valid censusMarked = true :=
  valid_node (by decide +kernel) primes115_valid primes116_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes118_valid : primes118.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes119_valid : primes119.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes117_valid : primes117.valid censusMarked = true :=
  valid_node (by decide +kernel) primes118_valid primes119_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes113_valid : primes113.valid censusMarked = true :=
  valid_node (by decide +kernel) primes114_valid primes117_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes122_valid : primes122.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes123_valid : primes123.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes121_valid : primes121.valid censusMarked = true :=
  valid_node (by decide +kernel) primes122_valid primes123_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes125_valid : primes125.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes126_valid : primes126.valid censusMarked = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes124_valid : primes124.valid censusMarked = true :=
  valid_node (by decide +kernel) primes125_valid primes126_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes120_valid : primes120.valid censusMarked = true :=
  valid_node (by decide +kernel) primes121_valid primes124_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes112_valid : primes112.valid censusMarked = true :=
  valid_node (by decide +kernel) primes113_valid primes120_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes96_valid : primes96.valid censusMarked = true :=
  valid_node (by decide +kernel) primes97_valid primes112_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes64_valid : primes64.valid censusMarked = true :=
  valid_node (by decide +kernel) primes65_valid primes96_valid

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem primes0_valid : primes0.valid censusMarked = true :=
  valid_node (by decide +kernel) primes1_valid primes64_valid

theorem censusPrime : ∀ p, censusMarked p = true → p.Prime :=
  marked_sound primes0_valid

end OMASeedPrimes


namespace OMASeedCoverage

abbrev Path := List ℕ × ℕ × ℕ

structure Row where
  candidate : ℕ
  atTwo : Path
  atFour : Path
  atEight : Path

def Covered (check : ℕ → ℕ → Path → Bool) (lo hi : ℕ) : Prop :=
  ∀ w, lo ≤ w → w < hi → w.Prime →
    ∀ j, j ∈ ([2, 4, 8] : List ℕ) → ∃ path, check w j path = true

def checkRow (check : ℕ → ℕ → Path → Bool) (w : ℕ) (row : Row) : Bool :=
  check w 2 row.atTwo && check w 4 row.atFour && check w 8 row.atEight

/-- A zero hint selects the next path row. Every other hint is checked as a proper divisor. -/
def checkBlock (check : ℕ → ℕ → Path → Bool) : ℕ → List ℕ → List Row → Bool
  | _, [], rows => rows.isEmpty
  | _, 0 :: _, [] => false
  | w, 0 :: hints, row :: rows =>
    (w == row.candidate) && checkRow check w row && checkBlock check (w + 1) hints rows
  | w, (d + 1) :: hints, rows =>
    decide (1 < d + 1 ∧ d + 1 < w ∧ w % (d + 1) = 0) &&
      checkBlock check (w + 1) hints rows

theorem rowSound {check : ℕ → ℕ → Path → Bool} {w : ℕ} {row : Row}
    (valid : checkRow check w row = true) :
    ∀ j, j ∈ ([2, 4, 8] : List ℕ) → ∃ path, check w j path = true := by
  simp only [checkRow, Bool.and_eq_true] at valid
  intro j member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨row.atTwo, valid.1.1⟩
  · exact ⟨row.atFour, valid.1.2⟩
  · exact ⟨row.atEight, valid.2⟩

theorem prepend {check : ℕ → ℕ → Path → Bool} {lo count : ℕ}
    (head : lo.Prime → ∀ j, j ∈ ([2, 4, 8] : List ℕ) → ∃ path, check lo j path = true)
    (tail : Covered check (lo + 1) (lo + 1 + count)) :
    Covered check lo (lo + (count + 1)) := by
  intro w lower upper prime j member
  by_cases same : w = lo
  · subst w
    exact head prime j member
  · exact tail w (by omega) (by omega) prime j member

theorem blockSound (check : ℕ → ℕ → Path → Bool) (lo : ℕ) (hints : List ℕ) (rows : List Row)
    (valid : checkBlock check lo hints rows = true) : Covered check lo (lo + hints.length) := by
  induction hints generalizing lo rows with
  | nil =>
    intro w lower upper
    have : w < lo := upper
    omega
  | cons hint hints ih =>
    cases hint with
    | zero =>
      cases rows with
      | nil =>
        cases valid
      | cons row rows =>
        simp only [checkBlock, Bool.and_eq_true] at valid
        exact prepend (fun _ => rowSound valid.1.2) (ih (lo + 1) rows valid.2)
    | succ d =>
      simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at valid
      refine prepend ?_ (ih (lo + 1) rows valid.2)
      intro prime
      have factors := prime.eq_one_or_self_of_dvd (d + 1)
        (Nat.dvd_of_mod_eq_zero valid.1.2.2)
      omega

def hintFactors : List ℕ :=
  [0, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

/-- Even candidates always use divisor two. Each base-37 digit labels an odd candidate's hint. -/
def decodeHints : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | count + 1, w, packed =>
    if w % 2 = 0 then
      2 :: decodeHints count (w + 1) packed
    else
      hintFactors[packed % 37]! :: decodeHints count (w + 1) (packed / 37)

theorem decodeHints_length (count w packed : ℕ) : (decodeHints count w packed).length = count := by
  induction count generalizing w packed with
  | zero => rfl
  | succ count ih =>
    unfold decodeHints
    split <;> simp only [List.length_cons, ih]

theorem packedSound (check : ℕ → ℕ → Path → Bool) (lo count packed : ℕ) (rows : List Row)
    (valid : checkBlock check lo (decodeHints count lo packed) rows = true) :
    Covered check lo (lo + count) := by
  simpa only [decodeHints_length] using blockSound check lo (decodeHints count lo packed) rows valid

theorem join {check : ℕ → ℕ → Path → Bool} {lo middle hi : ℕ}
    (left : Covered check lo middle) (right : Covered check middle hi) :
    Covered check lo hi := by
  intro w lower upper prime j member
  by_cases inLeft : w < middle
  · exact left w lower inLeft prime j member
  · exact right w (Nat.le_of_not_gt inLeft) upper prime j member

end OMASeedCoverage
namespace OMASeedCoverage

private def censusCheck : ℕ → ℕ → Path → Bool := OMASeedPaths.check OMASeedPrimes.censusMarked

private def rows2100 : List Row := [
  ⟨2111, ([], 13, 0), ([], 409, 0), ([], 17, 0)⟩,
  ⟨2113, ([], 5, 1), ([100193], 3, 1), ([], 17, 0)⟩,
  ⟨2129, ([], 17, 0), ([], 41, 0), ([8982398331281], 3, 1)⟩,
  ⟨2131, ([], 101, 0), ([10311071613961], 7, 1), ([], 17, 0)⟩,
  ⟨2137, ([], 5, 1), ([], 1361, 0), ([], 17, 0)⟩,
  ⟨2141, ([], 41, 0), ([10505982511081, 1818979], 5, 1), ([90641], 3, 1)⟩,
  ⟨2143, ([], 5, 1), ([10545293908801], 151, 0), ([507697], 97, 0)⟩,
  ⟨2153, ([], 5, 1), ([], 449, 0), ([], 17, 0)⟩,
  ⟨2161, ([2334961], 7, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨2179, ([], 13, 0), ([], 641, 0), ([], 17, 0)⟩,
  ⟨2203, ([], 5, 1), ([14321], 3, 1), ([], 17, 0)⟩,
  ⟨2207, ([], 5, 1), ([6449], 3, 1), ([], 17, 0)⟩,
  ⟨2213, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨2221, ([], 29, 0), ([], 761, 0), ([], 17, 0)⟩,
  ⟨2237, ([], 5, 1), ([], 89, 0), ([], 17, 2)⟩,
  ⟨2239, ([2506561], 859, 0), ([], 1609, 0), ([], 17, 0)⟩,
  ⟨2243, ([], 5, 1), ([282097], 17, 0), ([], 97, 0)⟩,
  ⟨2251, ([], 37, 0), ([8455121], 3, 1), ([], 17, 0)⟩,
  ⟨2267, ([], 5, 1), ([], 769, 0), ([], 17, 0)⟩,
  ⟨2269, ([2574181], 13, 0), ([], 17, 0), ([123169], 5, 1)⟩,
  ⟨2273, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨2281, ([2601481], 13, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨2287, ([], 5, 1), ([], 17, 0), ([1415160686881], 73, 0)⟩,
  ⟨2293, ([], 5, 1), ([], 17, 0), ([27457, 13729], 5, 1)⟩,
  ⟨2297, ([], 5, 1), ([], 17, 0), ([387487739811113113201622881], 43, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered2100 : Covered censusCheck 2100 2300 :=
  packedSound censusCheck 2100 200 714678139723765402470737721456598849620829448117839607336126186325359437939070535573468449965450944301447967598340873866259370555699842109468257164921956406
    rows2100 (by decide +kernel)

private def rows2300 : List Row := [
  ⟨2309, ([], 13, 0), ([], 257, 0), ([], 17, 0)⟩,
  ⟨2311, ([], 409, 0), ([14261650399921, 24877], 7, 1), ([], 257, 0)⟩,
  ⟨2333, ([], 5, 1), ([14812520333161, 7406260166581, 3703130083291], 113, 0), ([], 113, 0)⟩,
  ⟨2339, ([], 269, 0), ([], 137, 0), ([], 17, 0)⟩,
  ⟨2341, ([2740141], 19, 1), ([15016739919481], 7, 1), ([], 17, 0)⟩,
  ⟨2347, ([], 5, 1), ([], 769, 0), ([], 1889, 0)⟩,
  ⟨2351, ([2763601], 151, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨2357, ([], 5, 1), ([10601], 3, 1), ([], 17, 0)⟩,
  ⟨2371, ([], 13, 0), ([], 17, 0), ([], 353, 0)⟩,
  ⟨2377, ([], 5, 1), ([], 257, 0), ([], 17, 2)⟩,
  ⟨2381, ([2834581], 709, 0), ([], 41, 0), ([128879761], 11, 2)⟩,
  ⟨2383, ([], 5, 1), ([], 809, 0), ([], 17, 0)⟩,
  ⟨2389, ([2853661], 7, 1), ([], 17, 0), ([], 337, 0)⟩,
  ⟨2393, ([], 5, 1), ([], 977, 0), ([42961, 21481], 23, 0)⟩,
  ⟨2399, ([], 37, 0), ([], 17, 0), ([], 337, 0)⟩,
  ⟨2411, ([], 37, 0), ([21649], 5, 1), ([], 17, 0)⟩,
  ⟨2417, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨2423, ([], 5, 1), ([], 17, 0), ([11969], 19, 1)⟩,
  ⟨2437, ([], 5, 1), ([49177], 67, 0), ([], 17, 0)⟩,
  ⟨2441, ([], 1277, 0), ([17751747913681, 39802125367, 160492441], 11, 0), ([], 17, 0)⟩,
  ⟨2447, ([], 5, 1), ([17926928310241], 7, 1), ([], 433, 0)⟩,
  ⟨2459, ([3023341], 7, 1), ([4993], 11, 0), ([], 17, 0)⟩,
  ⟨2467, ([], 5, 1), ([], 17, 2), ([685998553976585716062039121], 37, 0)⟩,
  ⟨2473, ([], 5, 1), ([], 17, 0), ([88129], 5, 1)⟩,
  ⟨2477, ([], 5, 1), ([40993], 103, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered2300 : Covered censusCheck 2300 2500 :=
  packedSound censusCheck 2300 200 198214626737119223051660419288182264423604324964451118549306553101876281185526584762863823513569269855734481957293458790222392645443305301865810164111338743
    rows2300 (by decide +kernel)

private def rows2500 : List Row := [
  ⟨2503, ([], 5, 1), ([19625168885041], 7, 1), ([770294507532723563809373281], 67, 0)⟩,
  ⟨2521, ([], 53, 0), ([12809], 3, 1), ([], 17, 0)⟩,
  ⟨2531, ([], 1657, 0), ([], 17, 0), ([], 353, 0)⟩,
  ⟨2539, ([3223261], 7, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨2543, ([], 5, 1), ([20910067994401, 10455033997201], 113, 0), ([], 17, 0)⟩,
  ⟨2549, ([3248701, 1624351], 23, 0), ([221281, 110641], 7, 1), ([], 97, 0)⟩,
  ⟨2551, ([], 41, 0), ([], 233, 0), ([], 113, 0)⟩,
  ⟨2557, ([], 5, 1), ([21374349993001], 37, 0), ([], 17, 0)⟩,
  ⟨2579, ([], 13, 0), ([118057, 59029], 5, 1), ([], 17, 0)⟩,
  ⟨2591, ([3356641, 1678321, 839161], 241, 0), ([22534070892481, 11267035446241, 163151], 3, 1), ([], 17, 0)⟩,
  ⟨2593, ([], 5, 1), ([], 17, 0), ([1021857033354122706443395201, 840601], 7, 1)⟩,
  ⟨2609, ([3403441], 7, 1), ([], 17, 0), ([14081], 3, 1)⟩,
  ⟨2617, ([], 5, 1), ([], 113, 0), ([], 449, 0)⟩,
  ⟨2621, ([], 13, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨2633, ([], 5, 1), ([], 17, 0), ([9435632369], 19, 1)⟩,
  ⟨2647, ([], 5, 1), ([41953], 11, 0), ([], 17, 0)⟩,
  ⟨2657, ([], 5, 1), ([66697, 33349], 5, 1), ([], 17, 0)⟩,
  ⟨2659, ([3535141], 13, 2), ([], 193, 0), ([], 17, 0)⟩,
  ⟨2663, ([], 5, 1), ([2729], 3, 1), ([], 17, 0)⟩,
  ⟨2671, ([3567121], 13, 0), ([], 17, 0), ([4769873], 19, 1)⟩,
  ⟨2677, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨2683, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨2687, ([], 5, 1), ([418289], 3, 1), ([39841], 11, 0)⟩,
  ⟨2689, ([], 1021, 0), ([26141663089921], 43, 0), ([], 17, 0)⟩,
  ⟨2693, ([], 5, 1), ([], 193, 0), ([], 17, 0)⟩,
  ⟨2699, ([], 13, 0), ([], 137, 0), ([], 193, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered2500 : Covered censusCheck 2500 2700 :=
  packedSound censusCheck 2500 200 5089088177191954272223588686676746904093699379473890730552425911418184117110320911894388132115268805888414518043270641775046536565709572695265564632615234
    rows2500 (by decide +kernel)

private def rows2700 : List Row := [
  ⟨2707, ([], 5, 1), ([], 89, 0), ([9084272768177], 3, 1)⟩,
  ⟨2711, ([3674761], 7, 1), ([], 17, 2), ([], 881, 0)⟩,
  ⟨2713, ([], 5, 1), ([27087515908081], 7, 1), ([], 17, 0)⟩,
  ⟨2719, ([3696481, 1848241], 11, 0), ([76081], 109, 0), ([], 1153, 0)⟩,
  ⟨2729, ([3723721, 1861861, 930931], 211, 0), ([], 17, 0), ([], 193, 0)⟩,
  ⟨2731, ([3729181, 1864591, 116537], 3, 1), ([27813574403161], 313, 0), ([], 17, 0)⟩,
  ⟨2741, ([], 17, 0), ([69073, 34537], 7, 1), ([], 929, 0)⟩,
  ⟨2749, ([], 1093, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨2753, ([], 5, 1), ([28720688711041], 19, 1), ([3169], 5, 1)⟩,
  ⟨2767, ([], 5, 1), ([29309380625761], 103, 0), ([1954769], 3, 1)⟩,
  ⟨2777, ([], 5, 1), ([1007161], 13, 0), ([], 17, 0)⟩,
  ⟨2789, ([3889261], 19, 1), ([39041], 3, 1), ([], 1489, 0)⟩,
  ⟨2791, ([], 97, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨2797, ([], 5, 1), ([], 17, 0), ([1872879065707627614582548881], 61, 0)⟩,
  ⟨2801, ([], 17, 0), ([5892113], 3, 1), ([], 97, 0)⟩,
  ⟨2803, ([], 5, 1), ([], 17, 0), ([17569], 5, 1)⟩,
  ⟨2819, ([3973381], 7, 1), ([31575505195561, 15787752597781], 11, 0), ([], 17, 0)⟩,
  ⟨2833, ([], 5, 1), ([32207447120161], 19, 1), ([], 17, 0)⟩,
  ⟨2837, ([], 5, 1), ([], 17, 0), ([], 401, 0)⟩,
  ⟨2843, ([], 5, 1), ([], 41, 0), ([], 593, 0)⟩,
  ⟨2851, ([], 457, 0), ([33033825748201, 20719], 5, 1), ([], 17, 0)⟩,
  ⟨2857, ([], 5, 1), ([], 73, 0), ([8447888417], 3, 1)⟩,
  ⟨2861, ([], 41, 0), ([33499739936521], 43, 0), ([], 17, 0)⟩,
  ⟨2879, ([], 41, 0), ([96281], 3, 1), ([], 17, 0)⟩,
  ⟨2887, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨2897, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered2700 : Covered censusCheck 2700 2900 :=
  packedSound censusCheck 2700 200 893328372609620930444093916450547726103579653695595057384096619103203645092614936057641615464549574376472850437463379667676486337824709989518423101762202334
    rows2700 (by decide +kernel)

private def rows2900 : List Row := [
  ⟨2903, ([], 5, 1), ([], 617, 0), ([], 113, 0)⟩,
  ⟨2909, ([], 577, 0), ([], 17, 0), ([81769073], 3, 1)⟩,
  ⟨2917, ([], 5, 1), ([36200596007161, 167047], 19, 1), ([], 17, 0)⟩,
  ⟨2927, ([], 5, 1), ([36699563097121], 37, 0), ([], 17, 0)⟩,
  ⟨2939, ([], 61, 0), ([], 17, 0), ([2689], 5, 1)⟩,
  ⟨2953, ([], 5, 1), ([], 1993, 0), ([], 17, 0)⟩,
  ⟨2957, ([], 5, 1), ([], 97, 0), ([2922675510327687856940854801, 1461337755163843928470427401, 166236253, 83118127, 5194883], 3, 1)⟩,
  ⟨2963, ([], 5, 1), ([], 1489, 0), ([], 17, 0)⟩,
  ⟨2969, ([], 13, 0), ([520529], 3, 1), ([], 17, 0)⟩,
  ⟨2971, ([], 17, 0), ([], 73, 0), ([52721], 3, 1)⟩,
  ⟨2999, ([], 29, 0), ([40446026994001], 7, 1), ([], 17, 0)⟩,
  ⟨3001, ([4503001], 7, 1), ([], 17, 0), ([219937], 277, 0)⟩,
  ⟨3011, ([], 13, 0), ([], 17, 0), ([], 113, 0)⟩,
  ⟨3019, ([], 109, 0), ([971561], 3, 1), ([], 17, 0)⟩,
  ⟨3023, ([], 5, 1), ([41756356141921], 19, 1), ([], 17, 0)⟩,
  ⟨3037, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨3041, ([], 269, 0), ([], 17, 0), ([4565311649], 3, 1)⟩,
  ⟨3049, ([4648201], 13, 0), ([1972777], 47, 0), ([], 17, 0)⟩,
  ⟨3061, ([], 61, 0), ([], 41, 0), ([], 193, 0)⟩,
  ⟨3067, ([], 5, 1), ([40961], 3, 1), ([], 17, 0)⟩,
  ⟨3079, ([], 853, 0), ([], 17, 0), ([4289], 3, 1)⟩,
  ⟨3083, ([], 5, 1), ([], 521, 0), ([], 17, 0)⟩,
  ⟨3089, ([], 13, 0), ([], 41, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered2900 : Covered censusCheck 2900 3100 :=
  packedSound censusCheck 2900 200 212697712149456578957465342841596502460767956918405845508008531685775743551635956500016911444262534503307392117898748657529695651170704515394476232720948917
    rows2900 (by decide +kernel)

private def rows3100 : List Row := [
  ⟨3109, ([4832941], 43, 0), ([], 17, 0), ([272619736561, 136309868281], 7, 1)⟩,
  ⟨3119, ([4864081, 2432041, 1216021, 608011, 152003], 3, 1), ([], 17, 0), ([12614113], 37, 0)⟩,
  ⟨3121, ([], 101, 0), ([23833], 17, 0), ([], 17, 0)⟩,
  ⟨3137, ([], 5, 1), ([], 17, 0), ([1020955777], 353, 0)⟩,
  ⟨3163, ([], 5, 1), ([], 241, 0), ([18401], 3, 1)⟩,
  ⟨3167, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨3169, ([], 193, 0), ([], 521, 0), ([], 17, 0)⟩,
  ⟨3181, ([], 337, 0), ([], 17, 0), ([2609], 3, 1)⟩,
  ⟨3187, ([], 5, 1), ([], 17, 0), ([19553], 3, 1)⟩,
  ⟨3191, ([5091241], 13, 0), ([51841459657681], 1039, 0), ([], 17, 0)⟩,
  ⟨3203, ([], 5, 1), ([52625684652841], 7, 1), ([], 17, 0)⟩,
  ⟨3209, ([], 17, 0), ([53021116988881], 19, 1), ([], 97, 0)⟩,
  ⟨3217, ([], 5, 1), ([], 1193, 0), ([], 193, 0)⟩,
  ⟨3221, ([], 857, 0), ([], 17, 0), ([], 641, 0)⟩,
  ⟨3229, ([], 13, 0), ([5035777], 11, 2), ([], 113, 0)⟩,
  ⟨3251, ([], 17, 0), ([], 97, 0), ([6238867471966995629304138001, 14651557, 7325779], 5, 1)⟩,
  ⟨3253, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨3257, ([], 5, 1), ([56265351793201], 61, 0), ([], 17, 0)⟩,
  ⟨3259, ([], 89, 0), ([], 113, 0), ([], 17, 0)⟩,
  ⟨3271, ([], 13, 0), ([3761], 3, 1), ([], 17, 0)⟩,
  ⟨3299, ([], 37, 0), ([59224208663401], 631, 0), ([26321], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered3100 : Covered censusCheck 3100 3300 :=
  packedSound censusCheck 3100 200 5127892400465951022069073047903300066471812321265217846974233088240544675415825222761965479296157779690686783701343332719198093420372452599183092401786780
    rows3100 (by decide +kernel)

private def rows3300 : List Row := [
  ⟨3301, ([], 953, 0), ([], 673, 0), ([], 17, 0)⟩,
  ⟨3307, ([], 5, 1), ([], 17, 0), ([7152264447113294599592190001], 67, 0)⟩,
  ⟨3313, ([], 5, 1), ([], 17, 2), ([], 433, 0)⟩,
  ⟨3319, ([], 17, 0), ([60673495204561], 1783, 0), ([], 113, 0)⟩,
  ⟨3323, ([], 5, 1), ([], 17, 0), ([7433831871304980212936333041], 7, 1)⟩,
  ⟨3329, ([5541121], 19, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨3331, ([], 73, 0), ([], 97, 0), ([], 193, 0)⟩,
  ⟨3343, ([], 5, 1), ([62447565285601], 7, 1), ([], 17, 0)⟩,
  ⟨3347, ([], 5, 1), ([], 17, 0), ([126568289], 3, 1)⟩,
  ⟨3359, ([], 13, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨3361, ([], 37, 0), ([63803434067521], 19, 1), ([], 17, 0)⟩,
  ⟨3371, ([], 41, 0), ([286074553, 3469], 5, 1), ([], 17, 0)⟩,
  ⟨3373, ([], 5, 1), ([], 1433, 0), ([], 17, 0)⟩,
  ⟨3389, ([], 2089, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨3391, ([5749441, 2874721], 43, 0), ([], 17, 0), ([], 577, 0)⟩,
  ⟨3407, ([], 5, 1), ([67368757653601, 33684378826801], 11, 0), ([], 17, 0)⟩,
  ⟨3413, ([], 5, 1), ([67844579873881], 7, 1), ([], 97, 0)⟩,
  ⟨3433, ([], 5, 1), ([17014873], 1871, 0), ([6174243100657], 41, 2)⟩,
  ⟨3449, ([], 709, 0), ([], 17, 0), ([], 673, 0)⟩,
  ⟨3457, ([], 5, 1), ([71411395910401], 61, 0), ([], 17, 0)⟩,
  ⟨3461, ([], 373, 0), ([], 281, 0), ([], 17, 0)⟩,
  ⟨3463, ([], 5, 1), ([71908457116081], 43, 0), ([], 17, 0)⟩,
  ⟨3467, ([], 5, 1), ([324073, 5227], 1307, 0), ([2273], 3, 1)⟩,
  ⟨3469, ([], 1361, 0), ([], 977, 0), ([], 257, 0)⟩,
  ⟨3491, ([6093541], 7, 1), ([1257953], 3, 1), ([], 17, 0)⟩,
  ⟨3499, ([6121501], 37, 0), ([], 41, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered3300 : Covered censusCheck 3300 3500 :=
  packedSound censusCheck 3300 200 24281164216279695510174642473794761621224822256825030587883649858412665701069678443781756982576199210062897044793469874971850858570760986909355605116717969
    rows3300 (by decide +kernel)

private def rows3500 : List Row := [
  ⟨3511, ([2377], 29, 0), ([], 17, 0), ([11545603532287048008639073441], 523, 0)⟩,
  ⟨3517, ([], 5, 1), ([], 17, 0), ([4561, 2281], 7, 1)⟩,
  ⟨3527, ([], 5, 1), ([], 17, 0), ([], 577, 0)⟩,
  ⟨3529, ([6226921], 13, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨3533, ([], 5, 1), ([3795457, 1897729], 5, 1), ([], 17, 2)⟩,
  ⟨3539, ([6262261], 43, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨3541, ([], 13, 0), ([1018673], 3, 1), ([], 17, 0)⟩,
  ⟨3547, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨3557, ([], 5, 1), ([80039702379001, 164377, 82189], 5, 1), ([], 449, 0)⟩,
  ⟨3559, ([], 337, 0), ([4073], 3, 1), ([], 17, 0)⟩,
  ⟨3571, ([6376021], 919, 0), ([91097], 3, 1), ([], 97, 0)⟩,
  ⟨3581, ([], 53, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨3583, ([], 5, 1), ([82405696988161, 3307], 827, 0), ([1852158880337], 3, 1)⟩,
  ⟨3593, ([], 5, 1), ([], 281, 0), ([], 17, 0)⟩,
  ⟨3607, ([], 5, 1), ([], 241, 0), ([], 17, 0)⟩,
  ⟨3613, ([], 5, 1), ([], 17, 0), ([14518230822345220150035470161, 64617490822933], 7, 1)⟩,
  ⟨3617, ([], 5, 1), ([], 593, 0), ([], 193, 0)⟩,
  ⟨3623, ([], 5, 1), ([], 17, 2), ([], 1249, 0)⟩,
  ⟨3631, ([], 113, 0), ([], 233, 0), ([], 17, 0)⟩,
  ⟨3637, ([], 5, 1), ([], 89, 0), ([3025793], 3, 1)⟩,
  ⟨3643, ([], 5, 1), ([88065679279801], 7, 1), ([], 17, 0)⟩,
  ⟨3659, ([], 17, 0), ([11273], 3, 1), ([], 97, 0)⟩,
  ⟨3671, ([], 13, 0), ([90804535745041], 7, 1), ([34033], 7, 1)⟩,
  ⟨3673, ([], 5, 1), ([91002582641521, 87187], 71, 0), ([476630859169], 5, 1)⟩,
  ⟨3677, ([], 5, 1), ([7537, 3769], 5, 1), ([], 17, 0)⟩,
  ⟨3691, ([6811741], 7, 1), ([], 17, 0), ([], 241, 0)⟩,
  ⟨3697, ([], 5, 1), ([], 17, 0), ([226433], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered3500 : Covered censusCheck 3500 3700 :=
  packedSound censusCheck 3500 200 178901206547382741605540762078295075352455266299096932771002319161158892057235414254056058419374541889374618495000651405992974140457798296214169989950925665
    rows3500 (by decide +kernel)

private def rows3700 : List Row := [
  ⟨3701, ([6848701], 19, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨3709, ([6878341], 19, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨3719, ([], 17, 2), ([], 97, 0), ([52291313], 3, 1)⟩,
  ⟨3727, ([], 5, 1), ([14897], 3, 1), ([], 257, 0)⟩,
  ⟨3733, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨3739, ([], 13, 0), ([97721891587321], 127, 0), ([26801633], 3, 1)⟩,
  ⟨3761, ([], 17, 0), ([], 313, 0), ([144201041], 3, 1)⟩,
  ⟨3767, ([], 5, 1), ([], 353, 0), ([], 17, 0)⟩,
  ⟨3769, ([], 73, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨3779, ([], 193, 0), ([], 857, 0), ([], 17, 0)⟩,
  ⟨3793, ([], 5, 1), ([], 17, 0), ([4842577], 13, 0)⟩,
  ⟨3797, ([], 5, 1), ([5081], 3, 1), ([], 17, 2)⟩,
  ⟨3803, ([], 5, 1), ([2273], 3, 1), ([], 17, 0)⟩,
  ⟨3821, ([], 17, 0), ([106580598600841], 19, 1), ([], 449, 0)⟩,
  ⟨3823, ([], 5, 1), ([], 17, 0), ([], 257, 0)⟩,
  ⟨3833, ([], 5, 1), ([], 17, 0), ([], 193, 0)⟩,
  ⟨3847, ([], 5, 1), ([], 73, 2), ([], 17, 0)⟩,
  ⟨3851, ([7415101], 271, 0), ([], 17, 0), ([133102200929], 3, 1)⟩,
  ⟨3853, ([], 5, 1), ([], 521, 0), ([], 17, 0)⟩,
  ⟨3863, ([], 5, 1), ([], 457, 0), ([], 193, 0)⟩,
  ⟨3877, ([], 5, 1), ([], 137, 0), ([], 113, 0)⟩,
  ⟨3881, ([], 281, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨3889, ([], 17, 0), ([139121], 3, 1), ([6690134886869857], 449, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered3700 : Covered censusCheck 3700 3900 :=
  packedSound censusCheck 3700 200 541020342809567043882741250295801442751399255231151223997802266454872373280976081167382835926821186375027782290454965726047318587090530377497941661629565323
    rows3700 (by decide +kernel)

private def rows3900 : List Row := [
  ⟨3907, ([], 5, 1), ([], 569, 0), ([], 17, 0)⟩,
  ⟨3911, ([], 881, 0), ([], 113, 0), ([11126021519009], 3, 1)⟩,
  ⟨3917, ([], 5, 1), ([117702121433161], 7, 1), ([], 17, 0)⟩,
  ⟨3919, ([7679281], 13, 0), ([], 17, 0), ([], 353, 0)⟩,
  ⟨3923, ([], 5, 1), ([118424957312521], 7, 1), ([4232257, 2116129], 5, 1)⟩,
  ⟨3929, ([], 101, 0), ([], 17, 0), ([69312563009], 3, 1)⟩,
  ⟨3931, ([], 13, 0), ([4001], 3, 1), ([102001, 51001], 7, 1)⟩,
  ⟨3943, ([], 5, 1), ([], 457, 0), ([], 353, 0)⟩,
  ⟨3947, ([], 5, 1), ([206177], 3, 1), ([], 17, 0)⟩,
  ⟨3967, ([], 5, 1), ([123827985096961, 61913992548481, 5471], 3, 1), ([], 17, 0)⟩,
  ⟨3989, ([7956061, 3978031, 248627], 3, 1), ([126597797359321], 61, 0), ([], 17, 0)⟩,
  ⟨4001, ([], 181, 0), ([], 809, 0), ([], 17, 0)⟩,
  ⟨4003, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨4007, ([], 5, 1), ([50969], 3, 1), ([], 17, 0)⟩,
  ⟨4013, ([], 5, 1), ([51361], 61, 0), ([168673], 11, 2)⟩,
  ⟨4019, ([], 29, 0), ([2117561], 3, 1), ([], 17, 0)⟩,
  ⟨4021, ([8084221, 4042111], 23, 0), ([], 17, 0), ([], 241, 0)⟩,
  ⟨4027, ([], 5, 1), ([], 17, 0), ([9281], 3, 1)⟩,
  ⟨4049, ([8197201], 13, 0), ([4153], 67, 0), ([], 17, 0)⟩,
  ⟨4051, ([], 13, 0), ([134653912590601, 67326956295301], 11, 0), ([], 17, 0)⟩,
  ⟨4057, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨4073, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨4079, ([8319121], 7, 1), ([], 1129, 0), ([1187489], 3, 1)⟩,
  ⟨4091, ([], 41, 0), ([2753], 3, 1), ([], 17, 0)⟩,
  ⟨4093, ([], 5, 1), ([140325624258601], 367, 0), ([645137], 3, 1)⟩,
  ⟨4099, ([8400901, 4200451], 193, 0), ([], 17, 0), ([39846790905082125953947323601, 19923395452541062976973661801], 23, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered3900 : Covered censusCheck 3900 4100 :=
  packedSound censusCheck 3900 200 29098603961583315172842217408983814440171513183698316370449246734106791541553247871423333439461836822629688571860973291424754607697105355662500705022955695
    rows3900 (by decide +kernel)

private def rows4100 : List Row := [
  ⟨4111, ([], 53, 0), ([2833], 13, 0), ([], 17, 2)⟩,
  ⟨4127, ([], 5, 1), ([], 41, 0), ([], 1409, 0)⟩,
  ⟨4129, ([], 13, 0), ([], 17, 0), ([], 1601, 0)⟩,
  ⟨4133, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨4139, ([], 13, 0), ([], 17, 0), ([], 113, 0)⟩,
  ⟨4153, ([], 5, 1), ([148736558606641], 1933, 0), ([], 17, 0)⟩,
  ⟨4157, ([], 5, 1), ([], 17, 0), ([], 401, 0)⟩,
  ⟨4159, ([], 29, 0), ([2609], 3, 1), ([], 17, 0)⟩,
  ⟨4177, ([], 5, 1), ([152204644617121], 37, 0), ([], 17, 2)⟩,
  ⟨4201, ([8824201], 43, 0), ([], 17, 2), ([57601], 83, 0)⟩,
  ⟨4211, ([], 157, 0), ([], 521, 0), ([], 17, 0)⟩,
  ⟨4217, ([], 5, 1), ([158119127190961], 7, 1), ([46049], 3, 1)⟩,
  ⟨4219, ([], 1753, 0), ([8681], 3, 1), ([], 17, 0)⟩,
  ⟨4229, ([], 17, 0), ([159926614941241], 61, 0), ([], 113, 0)⟩,
  ⟨4231, ([8950681], 13, 0), ([], 17, 0), ([], 1697, 0)⟩,
  ⟨4241, ([8993041], 19, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨4243, ([], 5, 1), ([13913], 3, 1), ([], 17, 0)⟩,
  ⟨4253, ([], 5, 1), ([4513], 37, 0), ([], 17, 0)⟩,
  ⟨4259, ([], 13, 0), ([], 17, 0), ([], 113, 0)⟩,
  ⟨4261, ([], 37, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨4271, ([], 17, 0), ([2889841], 47, 0), ([49169], 3, 1)⟩,
  ⟨4273, ([], 5, 1), ([166686940621921], 19, 1), ([], 17, 0)⟩,
  ⟨4283, ([], 5, 1), ([], 457, 0), ([6637601], 3, 1)⟩,
  ⟨4289, ([9197761], 7, 1), ([], 193, 0), ([], 17, 0)⟩,
  ⟨4297, ([], 5, 1), ([], 73, 2), ([13649], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered4100 : Covered censusCheck 4100 4300 :=
  packedSound censusCheck 4100 200 178901484765305175042483713816690114308641639916855696252221317151700857224349839650785781031709352137642519815364760578514460782142020064218523104244683616
    rows4100 (by decide +kernel)

private def rows4300 : List Row := [
  ⟨4327, ([], 5, 1), ([], 17, 0), ([], 1409, 0)⟩,
  ⟨4337, ([], 5, 1), ([], 17, 0), ([], 257, 0)⟩,
  ⟨4339, ([], 17, 0), ([3001], 19, 1), ([], 1409, 0)⟩,
  ⟨4349, ([9456901], 7, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨4357, ([], 5, 1), ([180185667967801], 7, 1), ([], 17, 0)⟩,
  ⟨4363, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨4373, ([], 5, 1), ([], 41, 0), ([], 97, 0)⟩,
  ⟨4391, ([], 29, 0), ([185876186068081], 19, 1), ([], 17, 0)⟩,
  ⟨4397, ([], 5, 1), ([385857281], 3, 1), ([], 17, 0)⟩,
  ⟨4409, ([], 37, 0), ([], 433, 0), ([], 17, 0)⟩,
  ⟨4421, ([], 137, 0), ([428161], 7, 1), ([], 337, 0)⟩,
  ⟨4423, ([], 5, 1), ([191354095529521], 313, 0), ([], 17, 0)⟩,
  ⟨4441, ([], 13, 0), ([], 769, 0), ([], 401, 0)⟩,
  ⟨4447, ([], 5, 1), ([195541310802241, 2075257], 17, 0), ([], 17, 0)⟩,
  ⟨4451, ([], 13, 0), ([], 113, 0), ([], 17, 0)⟩,
  ⟨4457, ([], 5, 1), ([197306112896401, 98653056448201, 49326528224101], 1697, 0), ([], 17, 0)⟩,
  ⟨4463, ([], 5, 1), ([], 17, 0), ([2007689329], 5, 1)⟩,
  ⟨4481, ([], 1181, 0), ([], 1217, 0), ([], 17, 0)⟩,
  ⟨4483, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨4493, ([], 5, 1), ([], 1601, 0), ([], 17, 2)⟩
]

set_option maxRecDepth 4096 in
private theorem covered4300 : Covered censusCheck 4300 4500 :=
  packedSound censusCheck 4300 200 719635927063235580350321197049418781344013148927842388211501666041137716510816288641921548209192113951888153990809643449322258386947669810540909981161842008
    rows4300 (by decide +kernel)

private def rows4500 : List Row := [
  ⟨4507, ([], 5, 1), ([], 17, 0), ([2753], 3, 1)⟩,
  ⟨4513, ([], 5, 1), ([], 17, 0), ([], 433, 0)⟩,
  ⟨4517, ([], 5, 1), ([65729], 3, 1), ([], 17, 0)⟩,
  ⟨4519, ([], 13, 0), ([], 353, 0), ([], 17, 0)⟩,
  ⟨4523, ([], 5, 1), ([209255246392921, 449011, 112253], 3, 1), ([87575516285923735852545038641], 61, 0)⟩,
  ⟨4547, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨4549, ([], 281, 0), ([], 241, 0), ([], 17, 2)⟩,
  ⟨4561, ([10401361, 5200681, 2600341, 41941], 67, 0), ([2593], 1297, 0), ([], 17, 0)⟩,
  ⟨4567, ([], 5, 1), ([217517423692561], 7, 1), ([], 17, 0)⟩,
  ⟨4583, ([], 5, 1), ([220581676562161], 67, 0), ([], 17, 0)⟩,
  ⟨4591, ([], 173, 0), ([], 89, 0), ([], 113, 0)⟩,
  ⟨4597, ([], 5, 1), ([2441], 3, 1), ([], 17, 0)⟩,
  ⟨4603, ([], 5, 1), ([224457387568441], 7, 1), ([14069057], 3, 1)⟩,
  ⟨4621, ([], 137, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨4637, ([], 5, 1), ([735073], 157, 0), ([106872697560629412749637134161], 37, 0)⟩,
  ⟨4639, ([10760161], 7, 1), ([], 17, 0), ([370241], 3, 1)⟩,
  ⟨4643, ([], 5, 1), ([], 17, 0), ([], 577, 0)⟩,
  ⟨4649, ([], 13, 0), ([], 17, 0), ([], 353, 2)⟩,
  ⟨4651, ([10815901], 19, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨4657, ([], 5, 1), ([], 1049, 0), ([], 1361, 0)⟩,
  ⟨4663, ([], 5, 1), ([], 929, 0), ([], 17, 0)⟩,
  ⟨4673, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨4679, ([], 17, 0), ([468137], 3, 1), ([], 401, 0)⟩,
  ⟨4691, ([11002741, 5501371], 137, 0), ([589481], 3, 1), ([], 929, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered4500 : Covered censusCheck 4500 4700 :=
  packedSound censusCheck 4500 200 1979635859305635787975736817337181959266850055460758156504790461272410194388796976947712865598175485579242228824605141603564065914456547321600447065043968846
    rows4500 (by decide +kernel)

private def rows4700 : List Row := [
  ⟨4703, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨4721, ([11143921, 5571961], 11, 0), ([248373928220641], 7, 1), ([], 17, 0)⟩,
  ⟨4723, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨4729, ([], 1097, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨4733, ([], 5, 1), ([250908874430761], 19, 1), ([], 17, 0)⟩,
  ⟨4751, ([], 89, 0), ([], 17, 0), ([2592241], 409, 0)⟩,
  ⟨4759, ([11324041], 601, 0), ([], 41, 0), ([15569], 3, 1)⟩,
  ⟨4783, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨4787, ([], 5, 1), ([], 769, 0), ([], 17, 0)⟩,
  ⟨4789, ([], 13, 0), ([262996126749721, 8863], 277, 0), ([], 17, 0)⟩,
  ⟨4793, ([], 5, 1), ([263875895588401], 43, 0), ([14657], 3, 1)⟩,
  ⟨4799, ([11515201], 433, 0), ([], 1697, 0), ([], 17, 0)⟩,
  ⟨4801, ([11524801], 73, 0), ([265642053129601], 349, 0), ([], 17, 0)⟩,
  ⟨4813, ([], 5, 1), ([], 17, 0), ([4513], 37, 0)⟩,
  ⟨4817, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨4831, ([], 13, 2), ([13337], 3, 1), ([], 17, 0)⟩,
  ⟨4861, ([], 89, 0), ([8737], 17, 0), ([19997521], 83, 0)⟩,
  ⟨4871, ([11863321, 5931661], 11, 2), ([], 17, 0), ([2055953], 3, 1)⟩,
  ⟨4877, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨4889, ([], 29, 0), ([2113], 7, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered4700 : Covered censusCheck 4700 4900 :=
  packedSound censusCheck 4700 200 256151216370078908128161009429792631373090256506887030884045808540142484434840579199546179262532977087752504178031358127814913153742501634947376012002289541
    rows4700 (by decide +kernel)

private def rows4900 : List Row := [
  ⟨4903, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨4909, ([], 13, 0), ([290363573577481], 211, 0), ([], 337, 0)⟩,
  ⟨4919, ([], 13, 0), ([557033], 3, 1), ([], 17, 0)⟩,
  ⟨4931, ([], 229, 0), ([], 1721, 0), ([], 241, 0)⟩,
  ⟨4933, ([], 5, 1), ([296083677445561, 148041838722781, 74020919361391], 173, 0), ([], 17, 0)⟩,
  ⟨4937, ([], 5, 1), ([297045182406481, 202717, 101359], 5, 1), ([], 17, 0)⟩,
  ⟨4943, ([], 5, 1), ([14873017, 7436509], 5, 1), ([75169], 5, 1)⟩,
  ⟨4951, ([], 17, 2), ([147089], 3, 1), ([180515049583689406175358304801], 7, 1)⟩,
  ⟨4957, ([], 5, 1), ([301887881639401], 19, 1), ([], 17, 0)⟩,
  ⟨4967, ([], 5, 1), ([2953], 7, 1), ([], 17, 0)⟩,
  ⟨4969, ([], 97, 0), ([], 281, 0), ([], 17, 0)⟩,
  ⟨4973, ([], 5, 1), ([], 17, 0), ([1213250151073], 13, 0)⟩,
  ⟨4987, ([], 5, 1), ([23041], 41, 0), ([], 17, 0)⟩,
  ⟨4993, ([], 5, 1), ([310753671571201, 814873, 407437], 137, 0), ([], 17, 0)⟩,
  ⟨4999, ([12495001], 13, 0), ([], 41, 0), ([195000218662521871500349980001], 379, 0)⟩,
  ⟨5003, ([], 5, 1), ([], 313, 0), ([], 17, 0)⟩,
  ⟨5009, ([12545041], 79, 0), ([], 193, 0), ([], 17, 0)⟩,
  ⟨5011, ([], 17, 0), ([], 97, 0), ([], 257, 0)⟩,
  ⟨5021, ([12605221], 7, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨5023, ([], 5, 1), ([], 17, 2), ([147096865138001], 3, 1)⟩,
  ⟨5039, ([], 13, 0), ([45817], 739, 0), ([], 17, 0)⟩,
  ⟨5051, ([], 409, 0), ([], 17, 0), ([47297], 3, 1)⟩,
  ⟨5059, ([], 709, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨5077, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨5081, ([], 421, 0), ([], 17, 0), ([98737, 49369], 5, 1)⟩,
  ⟨5087, ([], 5, 1), ([], 41, 0), ([54808417], 7, 1)⟩,
  ⟨5099, ([], 193, 2), ([3169], 5, 1), ([13681, 6841], 11, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered4900 : Covered censusCheck 4900 5100 :=
  packedSound censusCheck 4900 200 5103202608044386793430384007603879960402897056576121086383738236972256838928332424814331786969501892891284952684885337703608061449207576531398554284276579
    rows4900 (by decide +kernel)

private def rows5100 : List Row := [
  ⟨5101, ([], 13, 0), ([], 953, 0), ([102000599297], 3, 1)⟩,
  ⟨5107, ([], 5, 1), ([], 1217, 0), ([], 17, 0)⟩,
  ⟨5113, ([], 5, 1), ([], 1601, 0), ([110273], 3, 1)⟩,
  ⟨5119, ([], 97, 0), ([], 17, 0), ([2593], 1297, 0)⟩,
  ⟨5147, ([], 5, 1), ([], 281, 0), ([], 193, 0)⟩,
  ⟨5153, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨5167, ([], 5, 1), ([], 521, 0), ([238673], 3, 1)⟩,
  ⟨5171, ([], 53, 0), ([15401], 3, 1), ([], 17, 0)⟩,
  ⟨5179, ([], 13, 0), ([], 353, 0), ([], 17, 0)⟩,
  ⟨5189, ([], 17, 0), ([362497225684921], 19, 1), ([], 1889, 0)⟩,
  ⟨5197, ([], 5, 1), ([], 457, 0), ([], 17, 0)⟩,
  ⟨5209, ([], 157, 0), ([15817], 11, 0), ([], 17, 0)⟩,
  ⟨5227, ([], 5, 1), ([], 17, 0), ([31436129], 3, 1)⟩,
  ⟨5231, ([], 13, 0), ([9853169], 3, 1), ([], 17, 0)⟩,
  ⟨5233, ([], 5, 1), ([252641], 3, 1), ([], 17, 0)⟩,
  ⟨5237, ([], 5, 1), ([], 1009, 0), ([35521, 17761], 83, 0)⟩,
  ⟨5261, ([], 29, 0), ([], 17, 0), ([], 193, 0)⟩,
  ⟨5273, ([], 5, 1), ([386545916455921, 193272958227961, 96636479113981], 23, 0), ([], 17, 0)⟩,
  ⟨5279, ([13933921, 6966961, 3483481, 1741741, 870871], 23, 0), ([], 17, 0), ([14929], 5, 1)⟩,
  ⟨5281, ([13944481, 224911, 14057], 3, 1), ([], 337, 0), ([], 17, 0)⟩,
  ⟨5297, ([], 5, 1), ([393631546143841, 21379], 5, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered5100 : Covered censusCheck 5100 5300 :=
  packedSound censusCheck 5100 200 536104445647280775420428687004119901028469410135894356386456348089642659185110336106712393807434546717357357713036226207394976557927089402028311203585629676
    rows5100 (by decide +kernel)

private def rows5300 : List Row := [
  ⟨5303, ([], 5, 1), ([], 41, 0), ([14897], 3, 1)⟩,
  ⟨5309, ([], 13, 2), ([397210669600681], 7, 1), ([], 17, 0)⟩,
  ⟨5323, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨5333, ([], 5, 1), ([], 41, 0), ([], 17, 2)⟩,
  ⟨5347, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨5351, ([], 13, 0), ([], 73, 0), ([], 113, 0)⟩,
  ⟨5381, ([], 257, 0), ([], 17, 2), ([], 1361, 0)⟩,
  ⟨5387, ([], 5, 1), ([], 17, 0), ([34369], 5, 1)⟩,
  ⟨5393, ([], 5, 1), ([], 257, 0), ([478801], 53, 0)⟩,
  ⟨5399, ([14574601], 7, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨5407, ([], 5, 1), ([36697], 59, 0), ([], 193, 0)⟩,
  ⟨5413, ([], 5, 1), ([], 193, 0), ([], 17, 0)⟩,
  ⟨5417, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨5419, ([], 17, 0), ([64991321], 3, 1), ([], 593, 0)⟩,
  ⟨5431, ([14747881], 43, 0), ([], 17, 0), ([], 193, 0)⟩,
  ⟨5437, ([], 5, 1), ([101281], 89, 0), ([], 17, 0)⟩,
  ⟨5441, ([14802241], 7, 1), ([], 89, 0), ([4453937], 3, 1)⟩,
  ⟨5443, ([], 5, 1), ([61129], 5, 1), ([], 17, 0)⟩,
  ⟨5449, ([], 181, 0), ([], 17, 0), ([286289], 3, 1)⟩,
  ⟨5471, ([14965921, 7482961], 67, 0), ([447957552824641], 7, 1), ([], 17, 0)⟩,
  ⟨5477, ([], 5, 1), ([], 337, 0), ([], 17, 0)⟩,
  ⟨5479, ([], 61, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨5483, ([], 5, 1), ([], 17, 0), ([2657], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered5300 : Covered censusCheck 5300 5500 :=
  packedSound censusCheck 5300 200 217525931951895571027689322962395844359373754018988295099809588198089565717475259660051197615634147130056546716049329252309177926883196883540212390686262142
    rows5300 (by decide +kernel)

private def rows5500 : List Row := [
  ⟨5501, ([], 61, 0), ([58073], 3, 1), ([], 17, 0)⟩,
  ⟨5503, ([], 5, 1), ([], 337, 0), ([], 17, 0)⟩,
  ⟨5507, ([], 5, 1), ([60689], 3, 1), ([], 1361, 0)⟩,
  ⟨5519, ([], 37, 0), ([], 113, 0), ([], 17, 0)⟩,
  ⟨5521, ([], 17, 0), ([], 41, 0), ([], 97, 0)⟩,
  ⟨5527, ([], 5, 1), ([], 17, 0), ([167675201], 3, 1)⟩,
  ⟨5531, ([15295981], 13, 0), ([], 281, 0), ([], 17, 2)⟩,
  ⟨5557, ([], 5, 1), ([], 17, 0), ([323233], 29, 0)⟩,
  ⟨5563, ([], 5, 1), ([], 1033, 0), ([246209], 3, 1)⟩,
  ⟨5569, ([], 13, 0), ([], 401, 0), ([], 17, 0)⟩,
  ⟨5573, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨5581, ([], 37, 0), ([], 113, 0), ([], 17, 0)⟩,
  ⟨5591, ([15629641], 7, 1), ([], 17, 0), ([477403877892627710415587657761], 7, 1)⟩,
  ⟨5623, ([], 5, 1), ([42209], 3, 1), ([32561], 3, 1)⟩,
  ⟨5639, ([], 1237, 0), ([], 313, 0), ([], 17, 0)⟩,
  ⟨5641, ([], 53, 0), ([506284233808081], 19, 1), ([], 17, 0)⟩,
  ⟨5647, ([], 5, 1), ([508441691977441], 157, 0), ([], 17, 0)⟩,
  ⟨5651, ([15966901], 7, 1), ([143401], 7, 1), ([], 17, 0)⟩,
  ⟨5653, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨5657, ([], 5, 1), ([2895449], 3, 1), ([524396077217672449293763039201, 2389], 5, 1)⟩,
  ⟨5659, ([], 313, 0), ([], 17, 0), ([120641], 3, 1)⟩,
  ⟨5669, ([16068781], 541, 0), ([], 17, 0), ([], 241, 0)⟩,
  ⟨5683, ([], 5, 1), ([521531600863561], 19, 1), ([], 17, 0)⟩,
  ⟨5689, ([], 13, 0), ([], 233, 0), ([], 17, 0)⟩,
  ⟨5693, ([], 5, 1), ([], 17, 0), ([551695542243992516533522242001], 7, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered5500 : Covered censusCheck 5500 5700 :=
  packedSound censusCheck 5500 200 2148729465378026753473641085715214483280796565388021897951157028729157468236588468766119984828876124571710537086103841280855556084894144732346273570369180344
    rows5500 (by decide +kernel)

private def rows5700 : List Row := [
  ⟨5701, ([], 29, 0), ([528170533481401], 7, 1), ([], 17, 0)⟩,
  ⟨5711, ([16307761], 73, 0), ([531886105050721], 37, 0), ([], 97, 0)⟩,
  ⟨5717, ([], 5, 1), ([534124836879961], 19, 1), ([], 17, 0)⟩,
  ⟨5737, ([], 5, 1), ([], 17, 0), ([], 449, 0)⟩,
  ⟨5741, ([], 13, 0), ([18289], 5, 1), ([], 17, 0)⟩,
  ⟨5743, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨5749, ([], 41, 0), ([546184333551001, 273092166775501, 3607], 11, 0), ([], 17, 0)⟩,
  ⟨5779, ([], 1193, 0), ([557674494389641], 7, 1), ([753937, 376969], 5, 1)⟩,
  ⟨5783, ([], 5, 1), ([23201], 3, 1), ([], 17, 0)⟩,
  ⟨5791, ([], 137, 0), ([562320950066881, 6531319], 5, 1), ([], 17, 0)⟩,
  ⟨5801, ([], 17, 0), ([3217], 1609, 0), ([641199135402615924239606983201], 19, 1)⟩,
  ⟨5807, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨5813, ([], 5, 1), ([], 233, 0), ([], 401, 0)⟩,
  ⟨5821, ([], 997, 0), ([35993], 3, 1), ([], 17, 0)⟩,
  ⟨5827, ([], 5, 1), ([9209], 3, 1), ([664553805143167296663260517841], 19, 1)⟩,
  ⟨5839, ([17046961, 274951, 34369], 5, 1), ([], 17, 0), ([17537857], 13, 0)⟩,
  ⟨5843, ([], 5, 1), ([26449], 5, 1), ([], 17, 0)⟩,
  ⟨5849, ([17105401], 1777, 0), ([], 41, 0), ([684893390706596023428802341601, 911899], 5, 1)⟩,
  ⟨5851, ([17117101, 8558551, 1069819], 5, 1), ([268529], 3, 1), ([], 17, 0)⟩,
  ⟨5857, ([], 5, 1), ([], 17, 0), ([33117811905137], 3, 1)⟩,
  ⟨5861, ([], 17, 0), ([590006627222521], 313, 0), ([3041], 3, 1)⟩,
  ⟨5867, ([], 5, 1), ([], 17, 0), ([], 433, 0)⟩,
  ⟨5869, ([], 17, 0), ([593234558157961], 19, 1), ([], 641, 0)⟩,
  ⟨5879, ([17281321], 211, 0), ([1756793], 3, 1), ([], 17, 0)⟩,
  ⟨5881, ([], 13, 0), ([], 137, 0), ([9374557851361], 11, 2)⟩,
  ⟨5897, ([], 5, 1), ([], 17, 0), ([164100593], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered5700 : Covered censusCheck 5700 5900 :=
  packedSound censusCheck 5700 200 1072018924184575969149214350695902235929263604582672693251763746641300999844764999537368009486836322713066734807988343196497922317684797606220062556867035185
    rows5700 (by decide +kernel)

private def rows5900 : List Row := [
  ⟨5903, ([], 5, 1), ([], 73, 0), ([], 257, 0)⟩,
  ⟨5923, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨5927, ([], 5, 1), ([], 1801, 0), ([], 17, 0)⟩,
  ⟨5939, ([], 97, 0), ([622047151150921], 7, 1), ([], 17, 0)⟩,
  ⟨5953, ([], 5, 1), ([], 761, 0), ([], 17, 0)⟩,
  ⟨5981, ([], 809, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨5987, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨6007, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨6011, ([], 13, 0), ([652765083979321], 151, 0), ([], 17, 0)⟩,
  ⟨6029, ([18174421], 7, 1), ([], 1361, 0), ([], 17, 2)⟩,
  ⟨6037, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨6043, ([], 5, 1), ([], 17, 0), ([889182196085208919731462706801], 7, 1)⟩,
  ⟨6047, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨6053, ([], 5, 1), ([35109377], 3, 1), ([], 881, 0)⟩,
  ⟨6067, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨6073, ([], 5, 1), ([23369], 3, 1), ([2161], 23, 0)⟩,
  ⟨6079, ([], 13, 0), ([682807963943041], 7, 1), ([], 17, 0)⟩,
  ⟨6089, ([], 13, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨6091, ([], 1789, 0), ([60497], 3, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered5900 : Covered censusCheck 5900 6100 :=
  packedSound censusCheck 5900 200 193385255419615676057526484816398407336233000249515316167275470823592021644378464626983330437431141117056500809475045771876652764540287839797383956655901299
    rows5900 (by decide +kernel)

private def rows6100 : List Row := [
  ⟨6101, ([18611101, 9305551, 581597], 3, 1), ([], 17, 0), ([], 241, 0)⟩,
  ⟨6113, ([], 5, 1), ([], 401, 0), ([], 17, 0)⟩,
  ⟨6121, ([], 197, 0), ([], 673, 0), ([], 1249, 0)⟩,
  ⟨6131, ([], 13, 0), ([], 593, 0), ([], 17, 0)⟩,
  ⟨6133, ([], 5, 1), ([], 193, 0), ([72977], 3, 1)⟩,
  ⟨6143, ([], 5, 1), ([996601, 498301], 7, 1), ([], 17, 0)⟩,
  ⟨6151, ([], 101, 0), ([], 337, 0), ([], 17, 0)⟩,
  ⟨6163, ([], 5, 1), ([], 17, 0), ([1040656368167377264876866268561], 151, 0)⟩,
  ⟨6173, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨6197, ([], 5, 1), ([], 17, 0), ([2681729], 3, 1)⟩,
  ⟨6199, ([19213801, 9606901], 37, 0), ([738340259307601], 7, 1), ([], 17, 0)⟩,
  ⟨6203, ([], 5, 1), ([], 17, 2), ([], 193, 0)⟩,
  ⟨6211, ([], 61, 0), ([744073986231721], 19, 1), ([], 17, 0)⟩,
  ⟨6217, ([], 5, 1), ([17877289], 19, 1), ([], 17, 0)⟩,
  ⟨6221, ([19350421], 7, 1), ([5281], 19, 1), ([2273], 3, 1)⟩,
  ⟨6229, ([], 953, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨6247, ([], 5, 1), ([], 17, 0), ([158881], 17, 0)⟩,
  ⟨6257, ([], 5, 1), ([23473], 11, 2), ([], 113, 0)⟩,
  ⟨6263, ([], 5, 1), ([769306941539281], 61, 0), ([], 17, 0)⟩,
  ⟨6269, ([], 17, 0), ([], 1297, 0), ([], 401, 0)⟩,
  ⟨6271, ([], 13, 0), ([], 17, 0), ([2735809], 19, 1)⟩,
  ⟨6277, ([], 5, 1), ([2609], 3, 1), ([2417], 3, 1)⟩,
  ⟨6287, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨6299, ([], 1753, 0), ([], 17, 0), ([2609], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered6100 : Covered censusCheck 6100 6300 :=
  packedSound censusCheck 6100 200 5099686237466146695810727821519165516508131951453826725292564629016212787429834512395539385926460969889261704671777227757078016752927304111721087691637780
    rows6100 (by decide +kernel)

private def rows6300 : List Row := [
  ⟨6301, ([19851301], 211, 0), ([], 977, 0), ([], 17, 0)⟩,
  ⟨6311, ([], 17, 0), ([], 41, 0), ([], 1553, 0)⟩,
  ⟨6317, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨6323, ([], 5, 1), ([799213353474121], 37, 0), ([], 97, 0)⟩,
  ⟨6329, ([20028121, 2917], 1459, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨6337, ([], 5, 1), ([], 1129, 0), ([10529], 3, 1)⟩,
  ⟨6343, ([], 5, 1), ([], 17, 0), ([], 1249, 0)⟩,
  ⟨6353, ([], 5, 1), ([], 1489, 0), ([], 17, 0)⟩,
  ⟨6359, ([20218441], 211, 0), ([118457], 3, 1), ([12433, 6217, 3109], 5, 1)⟩,
  ⟨6361, ([20231161], 19, 1), ([], 73, 2), ([], 17, 0)⟩,
  ⟨6367, ([], 5, 1), ([], 17, 0), ([13009], 5, 1)⟩,
  ⟨6373, ([], 5, 1), ([], 17, 0), ([], 337, 0)⟩,
  ⟨6379, ([], 17, 0), ([827904823636441, 413952411818221, 5741], 3, 1), ([393697], 101, 0)⟩,
  ⟨6389, ([], 1481, 0), ([], 1657, 0), ([], 17, 0)⟩,
  ⟨6397, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨6421, ([], 29, 0), ([], 257, 0), ([], 17, 0)⟩,
  ⟨6427, ([], 5, 1), ([], 233, 0), ([], 257, 0)⟩,
  ⟨6449, ([], 1297, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨6451, ([], 73, 0), ([], 17, 0), ([45553, 22777], 7, 1)⟩,
  ⟨6469, ([], 13, 0), ([], 17, 0), ([74669761], 487, 0)⟩,
  ⟨6473, ([], 5, 1), ([5657], 3, 1), ([1541043366884821594202274990241], 19, 1)⟩,
  ⟨6481, ([], 17, 0), ([], 41, 0), ([], 97, 0)⟩,
  ⟨6491, ([], 853, 0), ([], 1297, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered6300 : Covered censusCheck 6300 6500 :=
  packedSound censusCheck 6300 200 3312197279429302481886267044719691679272876023857855736824816403907846394385222482140134788393106685981225270843499198660781362422928980712081303248498989116
    rows6300 (by decide +kernel)

private def rows6500 : List Row := [
  ⟨6521, ([], 13, 2), ([], 929, 0), ([], 17, 0)⟩,
  ⟨6529, ([2273], 3, 1), ([908566414160641], 1657, 0), ([47960273], 3, 1)⟩,
  ⟨6547, ([], 5, 1), ([], 17, 0), ([88286578506289], 5, 1)⟩,
  ⟨6551, ([], 41, 0), ([], 569, 0), ([], 17, 0)⟩,
  ⟨6553, ([], 5, 1), ([], 17, 0), ([], 257, 0)⟩,
  ⟨6563, ([], 5, 1), ([], 41, 0), ([], 401, 0)⟩,
  ⟨6569, ([], 41, 0), ([174449777], 3, 1), ([], 17, 0)⟩,
  ⟨6571, ([], 29, 0), ([], 17, 0), ([4824529], 5, 1)⟩,
  ⟨6577, ([], 5, 1), ([], 17, 0), ([28067883521], 3, 1)⟩,
  ⟨6581, ([21654781], 199, 0), ([], 17, 0), ([7565999137], 29, 0)⟩,
  ⟨6599, ([], 13, 0), ([], 2017, 0), ([], 17, 0)⟩,
  ⟨6607, ([], 5, 1), ([952768151848801, 476384075924401, 19553], 3, 1), ([], 17, 2)⟩,
  ⟨6619, ([21905581], 157, 0), ([959708914083961], 7, 1), ([], 17, 0)⟩,
  ⟨6637, ([], 5, 1), ([], 353, 0), ([], 17, 0)⟩,
  ⟨6653, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨6659, ([2417], 3, 1), ([983118942141481], 313, 0), ([], 17, 0)⟩,
  ⟨6661, ([], 13, 2), ([], 1097, 0), ([], 17, 0)⟩,
  ⟨6673, ([], 5, 1), ([], 17, 0), ([1965798517192006174318617867841], 7, 1)⟩,
  ⟨6679, ([], 653, 0), ([], 17, 0), ([1979983413049786468835878190881, 4561, 2281], 7, 1)⟩,
  ⟨6689, ([], 73, 0), ([], 17, 0), ([18012193, 2357], 3, 1)⟩,
  ⟨6691, ([], 37, 0), ([], 1361, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered6500 : Covered censusCheck 6500 6700 :=
  packedSound censusCheck 6500 200 232009406355610954124532241011779777301783313029315864116122606338800374285035103692175362781423590858508002435001776607402230006702128093749984674093615383
    rows6500 (by decide +kernel)

private def rows6700 : List Row := [
  ⟨6701, ([], 53, 0), ([], 1297, 0), ([], 17, 0)⟩,
  ⟨6703, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨6709, ([], 89, 0), ([1012980702041881], 19, 1), ([], 17, 0)⟩,
  ⟨6719, ([], 17, 0), ([], 401, 0), ([567121], 233, 0)⟩,
  ⟨6733, ([], 5, 1), ([], 641, 0), ([], 433, 0)⟩,
  ⟨6737, ([], 5, 1), ([270913], 7, 1), ([], 17, 0)⟩,
  ⟨6761, ([], 53, 0), ([], 313, 0), ([], 17, 0)⟩,
  ⟨6763, ([], 5, 1), ([896633], 3, 1), ([], 17, 0)⟩,
  ⟨6779, ([], 17, 0), ([], 41, 0), ([3361], 41, 2)⟩,
  ⟨6781, ([], 13, 0), ([], 17, 2), ([2235218376926261154591200640721], 7, 1)⟩,
  ⟨6791, ([], 13, 0), ([], 17, 0), ([2261725257959372214454866526561], 67, 0)⟩,
  ⟨6793, ([], 5, 1), ([1064673544616401], 7, 1), ([], 17, 0)⟩,
  ⟨6803, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨6823, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨6827, ([], 5, 1), ([], 449, 0), ([], 17, 0)⟩,
  ⟨6829, ([23317621], 37, 0), ([], 881, 0), ([], 17, 0)⟩,
  ⟨6833, ([], 5, 1), ([], 41, 0), ([9281], 3, 1)⟩,
  ⟨6841, ([23399641], 7, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨6857, ([], 5, 1), ([], 449, 0), ([], 17, 0)⟩,
  ⟨6863, ([], 5, 1), ([], 1201, 0), ([], 17, 0)⟩,
  ⟨6869, ([], 13, 0), ([1113125340975961], 37, 0), ([], 97, 0)⟩,
  ⟨6871, ([23605321], 13, 0), ([], 881, 0), ([], 17, 2)⟩,
  ⟨6883, ([], 5, 1), ([], 17, 0), ([32401], 17, 0)⟩,
  ⟨6899, ([23798101, 11899051], 11, 0), ([64153, 32077], 43, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered6700 : Covered censusCheck 6700 6900 :=
  packedSound censusCheck 6700 200 5149099659000806097213624034256137090593391607575709603011782211353197484726916445404243396282972954733668983177664894879010631506041797800365337997139221
    rows6700 (by decide +kernel)

private def rows6900 : List Row := [
  ⟨6907, ([], 5, 1), ([1137962179404601], 211, 0), ([], 17, 0)⟩,
  ⟨6911, ([], 13, 0), ([], 17, 0), ([2601939223869084143320574039041], 7, 1)⟩,
  ⟨6917, ([], 5, 1), ([], 17, 0), ([2620065869331929312477540513521], 37, 0)⟩,
  ⟨6947, ([], 5, 1), ([35961377], 3, 1), ([], 17, 0)⟩,
  ⟨6949, ([], 17, 0), ([23521313], 3, 1), ([], 1297, 0)⟩,
  ⟨6959, ([], 101, 0), ([], 241, 0), ([], 17, 0)⟩,
  ⟨6961, ([], 41, 0), ([], 17, 0), ([14561], 3, 1)⟩,
  ⟨6967, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨6971, ([24297421, 12148711, 1518589], 5, 1), ([199721], 3, 1), ([], 113, 0)⟩,
  ⟨6977, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨6983, ([], 5, 1), ([26737], 29, 0), ([20897], 3, 1)⟩,
  ⟨6991, ([], 17, 0), ([], 193, 0), ([2852886023452302892838624391361], 7, 1)⟩,
  ⟨6997, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨7001, ([], 29, 0), ([1201186147014001, 438223], 61, 0), ([], 17, 2)⟩,
  ⟨7013, ([], 5, 1), ([], 17, 0), ([94231169], 3, 1)⟩,
  ⟨7019, ([], 53, 0), ([], 17, 0), ([], 401, 0)⟩,
  ⟨7027, ([], 5, 1), ([4289], 3, 1), ([], 17, 0)⟩,
  ⟨7039, ([], 593, 0), ([1227478418622721], 7, 1), ([5521], 11, 0)⟩,
  ⟨7043, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨7057, ([], 5, 1), ([], 17, 0), ([], 769, 0)⟩,
  ⟨7069, ([24985381, 12492691, 3123173], 3, 1), ([45553, 22777], 7, 1), ([], 17, 0)⟩,
  ⟨7079, ([], 53, 0), ([], 41, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered6900 : Covered censusCheck 6900 7100 :=
  packedSound censusCheck 6900 200 1854132341023125014476888278868186020557153039224917362695072427778539766551178537787793741218058387146239622059427439955974828947215345624425028371632191839
    rows6900 (by decide +kernel)

private def rows7100 : List Row := [
  ⟨7103, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨7109, ([2273], 3, 1), ([1277038707985081], 7, 1), ([], 17, 0)⟩,
  ⟨7121, ([], 1093, 0), ([], 17, 0), ([3305962252561564539639868534081], 7, 1)⟩,
  ⟨7127, ([], 5, 1), ([1290021770434321], 19, 1), ([3328312336388997401006408593441, 19804564948879], 5, 1)⟩,
  ⟨7129, ([], 13, 0), ([3769], 5, 1), ([], 17, 0)⟩,
  ⟨7151, ([], 29, 0), ([64673761, 32336881], 4021, 2), ([], 17, 0)⟩,
  ⟨7159, ([25625641], 19, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨7177, ([], 5, 1), ([67121], 3, 1), ([], 17, 0)⟩,
  ⟨7187, ([], 5, 1), ([18994169], 3, 1), ([3559189923408426206083558415761], 7, 1)⟩,
  ⟨7193, ([], 5, 1), ([], 17, 0), ([], 433, 0)⟩,
  ⟨7207, ([], 5, 1), ([], 857, 0), ([124674267053393], 19, 1)⟩,
  ⟨7211, ([25999261], 43, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨7213, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨7219, ([], 409, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨7229, ([], 17, 0), ([28001], 3, 1), ([378977], 3, 1)⟩,
  ⟨7237, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨7243, ([], 5, 1), ([], 41, 0), ([3787196907387793838002734260401], 7, 1)⟩,
  ⟨7247, ([], 5, 1), ([1379123153171041], 43, 0), ([], 17, 0)⟩,
  ⟨7253, ([], 5, 1), ([1383696091454041, 16447], 257, 0), ([], 17, 0)⟩,
  ⟨7283, ([], 5, 1), ([172993], 67, 0), ([], 17, 0)⟩,
  ⟨7297, ([], 5, 1), ([], 353, 0), ([], 113, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered7100 : Covered censusCheck 7100 7300 :=
  packedSound censusCheck 7100 200 178901989680143482062420421467736452916853744312509060573209005542034636697904878992218591406623972558985679314840580128932386212436657019228514908428908619
    rows7100 (by decide +kernel)

private def rows7300 : List Row := [
  ⟨7307, ([], 5, 1), ([], 641, 0), ([], 17, 0)⟩,
  ⟨7309, ([], 61, 0), ([1426927316116681, 713463658058341], 193, 0), ([4072243130959906082805380678161], 19, 1)⟩,
  ⟨7321, ([], 613, 0), ([], 569, 0), ([], 17, 0)⟩,
  ⟨7331, ([], 17, 0), ([], 409, 0), ([], 193, 0)⟩,
  ⟨7333, ([], 5, 1), ([5412481, 2706241], 7, 1), ([], 17, 0)⟩,
  ⟨7349, ([], 29, 0), ([], 577, 0), ([], 17, 0)⟩,
  ⟨7351, ([], 157, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨7369, ([], 37, 0), ([], 17, 0), ([4347488646554996077315997673121], 7, 1)⟩,
  ⟨7393, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨7411, ([], 1657, 0), ([1605761], 3, 1), ([], 673, 0)⟩,
  ⟨7417, ([], 5, 1), ([1513153965674161], 7, 1), ([], 17, 0)⟩,
  ⟨7433, ([], 5, 1), ([4049], 3, 1), ([21169], 5, 1)⟩,
  ⟨7451, ([27758701], 463, 0), ([328753, 164377, 82189], 5, 1), ([], 17, 0)⟩,
  ⟨7457, ([], 5, 1), ([], 257, 0), ([], 17, 0)⟩,
  ⟨7459, ([], 17, 0), ([], 41, 0), ([], 977, 0)⟩,
  ⟨7477, ([], 5, 1), ([1562714086384921], 67, 0), ([], 17, 0)⟩,
  ⟨7481, ([2677], 13, 0), ([4129], 5, 1), ([], 97, 0)⟩,
  ⟨7487, ([], 5, 1), ([51521], 3, 1), ([], 17, 0)⟩,
  ⟨7489, ([28042561, 14021281], 11, 0), ([], 17, 0), ([11948293873], 11, 0)⟩,
  ⟨7499, ([], 29, 0), ([], 17, 0), ([113847313], 7, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered7300 : Covered censusCheck 7300 7500 :=
  packedSound censusCheck 7300 200 5145514986596119788924189305231713940425752082635703339791019283481556706385949416425897111035084156007370041717344790339135722027677354370154803570553026
    rows7300 (by decide +kernel)

private def rows7500 : List Row := [
  ⟨7507, ([], 5, 1), ([], 313, 0), ([], 17, 0)⟩,
  ⟨7517, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨7523, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨7529, ([], 521, 0), ([], 17, 0), ([], 113, 0)⟩,
  ⟨7537, ([], 5, 1), ([393515153], 3, 1), ([], 17, 0)⟩,
  ⟨7541, ([28433341], 7, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨7547, ([], 5, 1), ([], 41, 0), ([], 241, 0)⟩,
  ⟨7549, ([], 53, 0), ([], 1201, 0), ([17681], 3, 1)⟩,
  ⟨7559, ([28569241], 13, 0), ([10294337], 3, 1), ([], 17, 0)⟩,
  ⟨7561, ([], 13, 0), ([3313], 1657, 0), ([15137], 3, 1)⟩,
  ⟨7573, ([], 5, 1), ([], 17, 0), ([5009], 3, 1)⟩,
  ⟨7577, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨7583, ([], 5, 1), ([1653233619284161], 19, 1), ([2273], 3, 1)⟩,
  ⟨7589, ([28796461, 14398231], 71, 0), ([], 113, 0), ([], 17, 2)⟩,
  ⟨7591, ([], 37, 0), ([], 17, 0), ([], 193, 0)⟩,
  ⟨7603, ([], 5, 1), ([5297209], 5, 1), ([9697], 13, 0)⟩,
  ⟨7607, ([], 5, 1), ([], 17, 0), ([3361], 41, 2)⟩,
  ⟨7621, ([], 181, 0), ([62761], 7, 1), ([], 17, 0)⟩,
  ⟨7639, ([], 13, 0), ([653929], 5, 1), ([], 17, 0)⟩,
  ⟨7643, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨7649, ([], 13, 0), ([488441], 3, 1), ([], 113, 0)⟩,
  ⟨7669, ([], 113, 0), ([], 17, 2), ([5982461418606007367329357759921], 79, 0)⟩,
  ⟨7673, ([], 5, 1), ([6402953], 3, 1), ([], 17, 0)⟩,
  ⟨7681, ([29498881], 7, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨7687, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨7691, ([], 13, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨7699, ([], 41, 0), ([], 17, 0), ([4241], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered7500 : Covered censusCheck 7500 7700 :=
  packedSound censusCheck 7500 200 62905314873298396544124407765976406619281536825228077207579131237363193139400313149684621755544274615446910205419161271513336028099789692225842543101305110
    rows7500 (by decide +kernel)

private def rows7700 : List Row := [
  ⟨7703, ([], 5, 1), ([], 17, 0), ([3617], 3, 1)⟩,
  ⟨7717, ([], 5, 1), ([], 401, 0), ([], 193, 0)⟩,
  ⟨7723, ([], 5, 1), ([16433], 3, 1), ([], 17, 0)⟩,
  ⟨7727, ([], 5, 1), ([], 17, 0), ([3793], 7, 1)⟩,
  ⟨7741, ([29961541], 13, 0), ([1795387818266281, 897693909133141], 11, 0), ([], 17, 0)⟩,
  ⟨7753, ([], 5, 1), ([], 113, 0), ([780257], 3, 1)⟩,
  ⟨7757, ([], 5, 1), ([1810277568880201], 37, 0), ([], 17, 0)⟩,
  ⟨7759, ([30101041, 15050521, 7525261, 3762631], 47, 0), ([7673], 3, 1), ([], 17, 0)⟩,
  ⟨7789, ([], 29, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨7793, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨7817, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨7823, ([], 5, 1), ([1872678935025121], 7, 1), ([], 17, 0)⟩,
  ⟨7829, ([30646621, 15323311], 127, 0), ([], 17, 0), ([2113], 7, 1)⟩,
  ⟨7841, ([], 17, 2), ([], 113, 0), ([95068962337], 7, 1)⟩,
  ⟨7853, ([], 5, 1), ([80809], 5, 1), ([], 449, 0)⟩,
  ⟨7867, ([], 5, 1), ([1915166802258361], 157, 0), ([], 673, 0)⟩,
  ⟨7873, ([], 5, 1), ([], 17, 0), ([], 401, 0)⟩,
  ⟨7877, ([], 5, 1), ([1924923108571321], 37, 0), ([], 17, 0)⟩,
  ⟨7879, ([], 97, 0), ([], 17, 0), ([7425724083402419885796284074081], 19, 1)⟩,
  ⟨7883, ([], 5, 1), ([269473], 67, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered7700 : Covered censusCheck 7700 7900 :=
  packedSound censusCheck 7700 200 251321966128838657287871548051351721198105824399565536039729471445352283995928876595634473916065412993196028891032547221432421741992847555205324743927766653
    rows7700 (by decide +kernel)

private def rows7900 : List Row := [
  ⟨7901, ([], 17, 0), ([], 857, 0), ([], 1153, 0)⟩,
  ⟨7907, ([], 5, 1), ([], 17, 0), ([], 577, 0)⟩,
  ⟨7919, ([], 61, 0), ([2137], 1069, 0), ([], 17, 0)⟩,
  ⟨7927, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨7933, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨7937, ([], 5, 1), ([], 17, 2), ([128321], 3, 1)⟩,
  ⟨7949, ([], 37, 0), ([919817], 3, 1), ([], 17, 0)⟩,
  ⟨7951, ([], 13, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨7963, ([], 5, 1), ([], 257, 0), ([], 17, 0)⟩,
  ⟨7993, ([], 5, 1), ([2473], 1237, 0), ([], 17, 0)⟩,
  ⟨8009, ([32072041], 397, 0), ([], 17, 0), ([22369], 5, 1)⟩,
  ⟨8011, ([], 17, 0), ([2897], 3, 1), ([33296161], 769, 0)⟩,
  ⟨8017, ([], 5, 1), ([2065463566649761, 33313928494351], 11, 0), ([], 17, 2)⟩,
  ⟨8039, ([], 13, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨8053, ([], 5, 1), ([2102813713977241], 7, 1), ([], 17, 0)⟩,
  ⟨8059, ([], 1013, 0), ([2109087644122681], 613, 0), ([], 97, 0)⟩,
  ⟨8069, ([32554381], 7, 1), ([6737], 3, 1), ([], 17, 0)⟩,
  ⟨8081, ([], 13, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨8087, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨8089, ([32715961], 127, 0), ([], 281, 0), ([], 17, 0)⟩,
  ⟨8093, ([], 5, 1), ([], 73, 0), ([], 593, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered7900 : Covered censusCheck 7900 8100 :=
  packedSound censusCheck 7900 200 540999182408585358763401636479354548368727602984940013217315830834964720506128444172363767385902414463144538760169355663675495769662999275001452692098918663
    rows7900 (by decide +kernel)

private def rows8100 : List Row := [
  ⟨8101, ([], 521, 0), ([], 17, 0), ([], 113, 0)⟩,
  ⟨8111, ([32894161], 7, 1), ([], 17, 0), ([70214609], 3, 1)⟩,
  ⟨8117, ([], 5, 1), ([], 17, 0), ([], 449, 0)⟩,
  ⟨8123, ([], 5, 1), ([2176886656315321], 7, 1), ([], 17, 0)⟩,
  ⟨8147, ([], 5, 1), ([11617], 37, 0), ([], 337, 0)⟩,
  ⟨8161, ([], 29, 0), ([], 1321, 0), ([559841], 3, 1)⟩,
  ⟨8167, ([], 5, 1), ([], 233, 0), ([], 17, 2)⟩,
  ⟨8171, ([], 37, 0), ([1055809], 5, 1), ([], 17, 0)⟩,
  ⟨8179, ([], 641, 0), ([], 17, 0), ([], 353, 0)⟩,
  ⟨8191, ([], 41, 0), ([2250700503367681], 19, 1), ([], 17, 0)⟩,
  ⟨8209, ([], 41, 0), ([], 17, 0), ([], 113, 0)⟩,
  ⟨8219, ([], 29, 0), ([], 17, 0), ([], 353, 0)⟩,
  ⟨8221, ([], 13, 0), ([4273, 2137], 1069, 0), ([], 17, 0)⟩,
  ⟨8231, ([33874681], 19, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨8233, ([], 5, 1), ([6128113], 557, 0), ([], 17, 0)⟩,
  ⟨8237, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨8243, ([], 5, 1), ([], 17, 0), ([2417], 3, 1)⟩,
  ⟨8263, ([], 5, 1), ([], 313, 0), ([], 97, 0)⟩,
  ⟨8269, ([34188181], 19, 1), ([2337663371801161, 294247, 36781], 53, 0), ([], 17, 0)⟩,
  ⟨8273, ([], 5, 1), ([2342189887957921, 4513], 37, 0), ([], 17, 0)⟩,
  ⟨8287, ([], 5, 1), ([], 17, 0), ([2609], 3, 1)⟩,
  ⟨8291, ([], 41, 0), ([], 233, 0), ([], 17, 0)⟩,
  ⟨8293, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨8297, ([], 5, 1), ([], 1321, 0), ([], 113, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered8100 : Covered censusCheck 8100 8300 :=
  packedSound censusCheck 8100 200 2322407564575515066804274024288544275371863466515165854813125840835816732289384611479507534531787469306648157047601780618049940480919385448099090318540348852
    rows8100 (by decide +kernel)

private def rows8300 : List Row := [
  ⟨8311, ([], 29, 0), ([], 17, 0), ([], 449, 0)⟩,
  ⟨8317, ([], 5, 1), ([], 1409, 0), ([], 641, 0)⟩,
  ⟨8329, ([34686121], 43, 0), ([], 89, 0), ([11580115765335601664901052325281, 22147], 7, 1)⟩,
  ⟨8353, ([], 5, 1), ([2434108483333441, 4513], 37, 0), ([], 17, 0)⟩,
  ⟨8363, ([], 5, 1), ([2969], 3, 1), ([], 193, 0)⟩,
  ⟨8369, ([], 29, 2), ([2452812076452961], 7, 1), ([], 17, 0)⟩,
  ⟨8377, ([], 5, 1), ([2462204190454321], 19, 1), ([8849], 3, 1)⟩,
  ⟨8387, ([], 5, 1), ([21577, 10789], 5, 1), ([], 17, 0)⟩,
  ⟨8389, ([3793], 7, 1), ([], 17, 0), ([414833], 3, 1)⟩,
  ⟨8419, ([], 13, 0), ([], 41, 0), ([4061137], 67, 0)⟩,
  ⟨8423, ([], 5, 1), ([], 17, 0), ([], 353, 0)⟩,
  ⟨8429, ([], 13, 0), ([4057], 2029, 0), ([], 17, 0)⟩,
  ⟨8431, ([35540881], 13, 0), ([], 113, 0), ([], 97, 2)⟩,
  ⟨8443, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨8447, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨8461, ([], 97, 0), ([2562458169483721], 157, 0), ([], 17, 0)⟩,
  ⟨8467, ([], 5, 1), ([], 89, 0), ([646433], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered8300 : Covered censusCheck 8300 8500 :=
  packedSound censusCheck 8300 200 222353667448571135493710309629561930636185917402512127411653720058371800531088574041359112745816569754807813210831703468211897785294910732215901350850763343
    rows8300 (by decide +kernel)

private def rows8500 : List Row := [
  ⟨8501, ([], 1637, 0), ([], 41, 0), ([13637354616820151344384011534001, 14737, 7369], 5, 1)⟩,
  ⟨8513, ([], 5, 1), ([], 457, 0), ([], 257, 0)⟩,
  ⟨8521, ([], 17, 0), ([623041], 7, 1), ([], 353, 0)⟩,
  ⟨8527, ([], 5, 1), ([46126361], 3, 1), ([], 17, 0)⟩,
  ⟨8537, ([], 5, 1), ([], 1489, 0), ([], 17, 0)⟩,
  ⟨8539, ([], 601, 0), ([2658263686329721, 1870951], 17, 0), ([], 17, 2)⟩,
  ⟨8543, ([], 5, 1), ([], 17, 0), ([], 1361, 0)⟩,
  ⟨8563, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨8573, ([], 5, 1), ([6165017], 3, 1), ([], 17, 0)⟩,
  ⟨8581, ([], 17, 0), ([], 89, 0), ([14698506883512087408187094599921, 11587, 2897], 3, 1)⟩,
  ⟨8597, ([], 5, 1), ([2731226460455641], 37, 2), ([], 17, 0)⟩,
  ⟨8599, ([], 89, 0), ([16673], 3, 1), ([], 17, 0)⟩,
  ⟨8609, ([], 53, 0), ([], 233, 0), ([], 17, 0)⟩,
  ⟨8623, ([], 5, 1), ([], 449, 0), ([], 113, 0)⟩,
  ⟨8627, ([], 5, 1), ([], 17, 0), ([15340813444889206185326671111441, 7309], 5, 1)⟩,
  ⟨8629, ([], 937, 0), ([2772119068924441, 219829], 19, 1), ([], 17, 0)⟩,
  ⟨8641, ([], 73, 0), ([], 137, 0), ([], 17, 0)⟩,
  ⟨8647, ([], 5, 1), ([2795321985115441], 19, 1), ([], 17, 0)⟩,
  ⟨8663, ([], 5, 1), ([4817], 3, 1), ([], 17, 0)⟩,
  ⟨8669, ([], 53, 0), ([8513], 3, 1), ([134257, 67129], 5, 1)⟩,
  ⟨8677, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨8681, ([3701], 3, 1), ([3761], 3, 1), ([], 17, 0)⟩,
  ⟨8689, ([], 13, 2), ([], 17, 0), ([], 401, 0)⟩,
  ⟨8693, ([], 5, 1), ([2855280128463001, 1427640064231501], 11, 0), ([], 17, 0)⟩,
  ⟨8699, ([], 661, 0), ([1563137], 3, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered8500 : Covered censusCheck 8500 8700 :=
  packedSound censusCheck 8500 200 5089088386416492514454110618290805011197987430001899623368749302658181444144168460707910341486468973974053304508308878819941974628788452301440167361082816
    rows8500 (by decide +kernel)

private def rows8700 : List Row := [
  ⟨8707, ([], 5, 1), ([182209], 19, 1), ([], 17, 0)⟩,
  ⟨8713, ([], 5, 1), ([], 17, 0), ([], 977, 0)⟩,
  ⟨8719, ([38010481, 19005241], 757, 0), ([], 17, 0), ([16699498366563032220231304758721, 9604671504577], 227, 0)⟩,
  ⟨8731, ([], 13, 0), ([2905533969095161, 1487359], 5, 1), ([], 17, 0)⟩,
  ⟨8737, ([], 5, 1), ([29058137], 3, 1), ([16977302620692158288294012895361, 2917], 1459, 0)⟩,
  ⟨8741, ([], 13, 0), ([639361, 319681], 11, 2), ([], 17, 0)⟩,
  ⟨8747, ([], 5, 1), ([], 17, 0), ([17133378791288305586675851583281], 43, 0)⟩,
  ⟨8753, ([], 5, 1), ([], 17, 0), ([8464033], 43, 0)⟩,
  ⟨8761, ([38377561, 19188781, 9594391], 19, 1), ([29009], 3, 1), ([], 17, 0)⟩,
  ⟨8779, ([38535421, 19267711], 109, 0), ([11953], 43, 0), ([], 17, 0)⟩,
  ⟨8783, ([], 5, 1), ([2975373806052961, 6907], 11, 0), ([], 17, 0)⟩,
  ⟨8803, ([], 5, 1), ([182713], 7, 1), ([], 17, 0)⟩,
  ⟨8807, ([], 5, 1), ([], 577, 0), ([2472209], 3, 1)⟩,
  ⟨8819, ([], 13, 0), ([3024456724303561], 37, 0), ([], 97, 0)⟩,
  ⟨8821, ([], 53, 0), ([], 17, 0), ([], 337, 0)⟩,
  ⟨8831, ([38993281], 19, 1), ([], 17, 0), ([784978609], 5, 1)⟩,
  ⟨8837, ([], 5, 1), ([], 1721, 0), ([], 17, 0)⟩,
  ⟨8839, ([], 433, 0), ([3051986019891121], 37, 0), ([], 97, 0)⟩,
  ⟨8849, ([], 37, 0), ([], 17, 2), ([], 113, 0)⟩,
  ⟨8861, ([], 13, 0), ([4057], 2029, 0), ([], 353, 0)⟩,
  ⟨8863, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨8867, ([], 5, 1), ([], 401, 0), ([], 17, 0)⟩,
  ⟨8887, ([], 5, 1), ([], 193, 0), ([], 113, 0)⟩,
  ⟨8893, ([], 5, 1), ([], 17, 0), ([865889], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered8700 : Covered censusCheck 8700 8900 :=
  packedSound censusCheck 8700 200 729161910377953408404491067052397992770413101033487646686061998431658123463255489922853758247098814573231336317228727466405801512493319241547372611468201069
    rows8700 (by decide +kernel)

private def rows8900 : List Row := [
  ⟨8923, ([], 5, 1), ([], 17, 0), ([581377], 7, 1)⟩,
  ⟨8929, ([], 17, 0), ([179897], 3, 1), ([52081, 26041], 29, 0)⟩,
  ⟨8933, ([], 5, 1), ([], 17, 0), ([429448568047777, 214724284023889], 5, 1)⟩,
  ⟨8941, ([39970741], 7, 1), ([], 41, 0), ([20420142261830913650922659318161], 7, 1)⟩,
  ⟨8951, ([], 337, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨8963, ([], 5, 1), ([10932881], 3, 1), ([], 257, 0)⟩,
  ⟨8969, ([40221481], 7, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨8971, ([], 109, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨8999, ([], 97, 0), ([], 257, 0), ([], 17, 2)⟩,
  ⟨9001, ([], 13, 0), ([], 17, 0), ([13681, 6841], 11, 0)⟩,
  ⟨9007, ([], 5, 1), ([5273], 3, 1), ([], 17, 0)⟩,
  ⟨9011, ([], 41, 0), ([727924601], 3, 1), ([597805009], 5, 1)⟩,
  ⟨9013, ([], 5, 1), ([], 1721, 0), ([], 17, 0)⟩,
  ⟨9029, ([], 41, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨9041, ([40869841], 13, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨9043, ([], 5, 1), ([52697], 3, 1), ([], 241, 0)⟩,
  ⟨9049, ([40942201], 7, 1), ([30313], 23, 0), ([], 17, 0)⟩,
  ⟨9059, ([], 37, 0), ([], 17, 0), ([], 337, 0)⟩,
  ⟨9067, ([], 5, 1), ([3379282250809561, 22369], 5, 1), ([], 17, 0)⟩,
  ⟨9091, ([], 17, 0), ([961633], 283, 0), ([], 97, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered8900 : Covered censusCheck 8900 9100 :=
  packedSound censusCheck 8900 200 198213318080547899192763139354144416327196494446513415317350525203269033840584060380081079641157134166364069690331771384297532021854877847957367997041159357
    rows8900 (by decide +kernel)

private def rows9100 : List Row := [
  ⟨9103, ([], 5, 1), ([], 17, 0), ([25121441], 3, 1)⟩,
  ⟨9109, ([41486941], 7, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨9127, ([], 5, 1), ([], 17, 0), ([14339199713], 3, 1)⟩,
  ⟨9133, ([], 5, 1), ([728969], 3, 1), ([2126889500874337], 131, 0)⟩,
  ⟨9137, ([], 5, 1), ([], 17, 0), ([7693682449], 5, 1)⟩,
  ⟨9151, ([41870401], 7, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨9157, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨9161, ([], 61, 0), ([], 17, 0), ([], 577, 0)⟩,
  ⟨9173, ([], 5, 1), ([3540100393778521], 7, 1), ([], 17, 2)⟩,
  ⟨9181, ([], 29, 0), ([], 41, 2), ([25240032132945113518830025546321, 45306259], 19, 1)⟩,
  ⟨9187, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨9199, ([], 13, 0), ([], 17, 0), ([2352620801], 3, 1)⟩,
  ⟨9203, ([], 5, 1), ([28297, 14149], 5, 1), ([], 17, 0)⟩,
  ⟨9209, ([], 13, 0), ([3596001764936881], 7, 1), ([], 17, 0)⟩,
  ⟨9221, ([], 293, 0), ([], 193, 0), ([], 17, 0)⟩,
  ⟨9227, ([], 5, 1), ([3624199422112921], 661, 0), ([], 97, 0)⟩,
  ⟨9239, ([], 29, 0), ([], 17, 0), ([96902209], 5, 1)⟩,
  ⟨9241, ([42698041], 97, 2), ([], 433, 0), ([], 17, 0)⟩,
  ⟨9257, ([], 5, 1), ([], 17, 0), ([10051141173569], 3, 1)⟩,
  ⟨9277, ([], 5, 1), ([3213377], 3, 1), ([], 17, 0)⟩,
  ⟨9281, ([], 37, 0), ([], 73, 0), ([91153], 7, 1)⟩,
  ⟨9283, ([], 5, 1), ([3712986807489961], 37, 0), ([11090353], 11, 0)⟩,
  ⟨9293, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered9100 : Covered censusCheck 9100 9300 :=
  packedSound censusCheck 9100 200 1076909285132510166158850571790432367258310420338593741246275766741641715410847037419565523362959745072566961336500498605554484567014580601917927220240496648
    rows9100 (by decide +kernel)

private def rows9300 : List Row := [
  ⟨9311, ([], 89, 0), ([3757987324633921], 37, 0), ([], 17, 0)⟩,
  ⟨9319, ([43421881], 7, 1), ([9985057], 41, 0), ([], 17, 0)⟩,
  ⟨9323, ([], 5, 1), ([2417], 3, 1), ([], 17, 2)⟩,
  ⟨9337, ([], 5, 1), ([], 449, 0), ([], 113, 0)⟩,
  ⟨9341, ([], 109, 0), ([], 17, 0), ([1095569], 3, 1)⟩,
  ⟨9343, ([], 5, 1), ([3881], 3, 1), ([], 17, 0)⟩,
  ⟨9349, ([], 797, 0), ([], 1217, 0), ([], 1601, 0)⟩,
  ⟨9371, ([], 17, 0), ([2897], 3, 1), ([23211889], 5, 1)⟩,
  ⟨9377, ([], 5, 1), ([2609], 3, 1), ([], 17, 0)⟩,
  ⟨9391, ([], 13, 0), ([], 241, 0), ([], 17, 0)⟩,
  ⟨9397, ([], 5, 1), ([], 89, 0), ([], 97, 0)⟩,
  ⟨9403, ([], 5, 1), ([], 17, 2), ([], 577, 0)⟩,
  ⟨9413, ([], 5, 1), ([], 1361, 0), ([], 17, 0)⟩,
  ⟨9419, ([44358781], 13, 2), ([], 1993, 0), ([], 113, 0)⟩,
  ⟨9421, ([], 41, 0), ([], 521, 0), ([], 17, 0)⟩,
  ⟨9431, ([], 17, 0), ([13633], 17, 0), ([], 353, 0)⟩,
  ⟨9433, ([], 5, 1), ([], 17, 0), ([3313], 1657, 0)⟩,
  ⟨9437, ([], 5, 1), ([], 17, 0), ([13009], 5, 1)⟩,
  ⟨9439, ([], 17, 0), ([], 73, 0), ([], 2081, 0)⟩,
  ⟨9461, ([], 641, 0), ([], 17, 0), ([20369], 3, 1)⟩,
  ⟨9463, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨9467, ([], 5, 1), ([], 17, 0), ([3041], 3, 1)⟩,
  ⟨9473, ([], 5, 1), ([], 97, 0), ([], 1409, 0)⟩,
  ⟨9479, ([5009], 3, 1), ([2441], 3, 1), ([], 17, 0)⟩,
  ⟨9491, ([], 601, 0), ([4057120416902281, 4736653], 13, 0), ([], 17, 0)⟩,
  ⟨9497, ([], 5, 1), ([], 1217, 0), ([], 17, 2)⟩
]

set_option maxRecDepth 4096 in
private theorem covered9300 : Covered censusCheck 9300 9500 :=
  packedSound censusCheck 9300 200 536054691553584918302220820417949541723044904807487695579676848976651115981264124902724464163430641990969003319432270483839166735337805596747161405077910075
    rows9300 (by decide +kernel)

private def rows9500 : List Row := [
  ⟨9511, ([], 13, 0), ([], 17, 0), ([], 257, 0)⟩,
  ⟨9521, ([], 13, 0), ([], 337, 0), ([], 193, 0)⟩,
  ⟨9533, ([], 5, 1), ([15641], 3, 1), ([], 97, 0)⟩,
  ⟨9539, ([45496261], 7, 1), ([], 17, 0), ([], 769, 0)⟩,
  ⟨9547, ([], 5, 1), ([], 337, 0), ([], 17, 0)⟩,
  ⟨9551, ([], 1613, 0), ([], 449, 0), ([], 17, 0)⟩,
  ⟨9587, ([], 5, 1), ([], 113, 0), ([2833], 13, 0)⟩,
  ⟨9601, ([], 17, 0), ([], 353, 0), ([2417], 3, 1)⟩,
  ⟨9613, ([], 5, 1), ([], 17, 0), ([147373873], 1511, 0)⟩,
  ⟨9619, ([46262581], 43, 0), ([1256009], 3, 1), ([], 17, 0)⟩,
  ⟨9623, ([], 5, 1), ([], 113, 0), ([], 193, 0)⟩,
  ⟨9629, ([46358821], 19, 1), ([9929089], 5, 1), ([], 17, 0)⟩,
  ⟨9631, ([46378081, 23189041, 11594521], 19, 1), ([], 17, 0), ([], 353, 0)⟩,
  ⟨9643, ([], 5, 1), ([], 281, 0), ([37382413617586929575324452407601, 537853, 268927], 11, 0)⟩,
  ⟨9649, ([], 61, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨9661, ([2801], 3, 1), ([1127969], 3, 1), ([], 17, 0)⟩,
  ⟨9677, ([], 5, 1), ([4384630176930121], 7, 1), ([], 193, 0)⟩,
  ⟨9679, ([], 701, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨9689, ([46938361, 23469181], 11, 0), ([], 89, 0), ([1090721], 3, 1)⟩,
  ⟨9697, ([], 5, 1), ([23369], 3, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered9500 : Covered censusCheck 9500 9700 :=
  packedSound censusCheck 9500 200 178901580081268060396030645038159243767609500845824666660513346737261580686252573737240600508450120199494431299301656147072224495348721159388480389436187537
    rows9500 (by decide +kernel)

private def rows9700 : List Row := [
  ⟨9719, ([], 13, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨9721, ([47248921], 7, 1), ([4464920976830641], 397, 0), ([], 17, 0)⟩,
  ⟨9733, ([], 5, 1), ([], 17, 0), ([], 337, 0)⟩,
  ⟨9739, ([7237], 7, 1), ([], 17, 0), ([138401], 3, 1)⟩,
  ⟨9743, ([], 5, 1), ([], 17, 0), ([], 337, 0)⟩,
  ⟨9749, ([], 41, 0), ([], 17, 0), ([11057], 19, 1)⟩,
  ⟨9767, ([], 5, 1), ([], 17, 0), ([], 1489, 0)⟩,
  ⟨9769, ([], 641, 0), ([], 673, 0), ([], 17, 0)⟩,
  ⟨9781, ([], 13, 0), ([], 1697, 0), ([], 17, 0)⟩,
  ⟨9787, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨9791, ([47931841], 7, 1), ([], 1409, 0), ([], 113, 0)⟩,
  ⟨9803, ([], 5, 1), ([13441], 11, 0), ([], 17, 0)⟩,
  ⟨9811, ([], 37, 0), ([], 17, 0), ([4657], 17, 0)⟩,
  ⟨9817, ([], 5, 1), ([], 17, 0), ([43132073071666513821381770500321], 19, 1)⟩,
  ⟨9829, ([], 1801, 0), ([2119913], 3, 1), ([], 17, 0)⟩,
  ⟨9833, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨9839, ([], 17, 0), ([4685693170329121], 7, 1), ([703249], 5, 1)⟩,
  ⟨9851, ([48521101], 7, 1), ([], 17, 0), ([2161], 23, 0)⟩,
  ⟨9857, ([], 5, 1), ([368633], 3, 1), ([], 17, 0)⟩,
  ⟨9859, ([], 13, 0), ([11382353], 3, 1), ([148807921], 47, 0)⟩,
  ⟨9871, ([], 61, 0), ([], 641, 0), ([], 17, 0)⟩,
  ⟨9883, ([], 5, 1), ([], 233, 0), ([], 17, 0)⟩,
  ⟨9887, ([], 5, 1), ([4777801923583681], 7, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered9700 : Covered censusCheck 9700 9900 :=
  packedSound censusCheck 9700 200 1255563618397510039890450961252779986300540725447069006846800867652470446014837985629522683234262571121698957550444057653654476369932459713432577159770688828
    rows9700 (by decide +kernel)

private def rows9900 : List Row := [
  ⟨9901, ([], 13, 2), ([1607513], 3, 1), ([], 17, 2)⟩,
  ⟨9907, ([], 5, 1), ([2788529], 3, 1), ([], 193, 0)⟩,
  ⟨9923, ([], 5, 1), ([4847769586916521], 7, 1), ([], 17, 0)⟩,
  ⟨9929, ([], 113, 0), ([9383281], 379, 0), ([9521], 3, 1)⟩,
  ⟨9931, ([], 41, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨9941, ([], 17, 0), ([], 97, 0), ([32993], 3, 1)⟩,
  ⟨9949, ([], 17, 0), ([], 41, 0), ([28513], 53, 0)⟩,
  ⟨9967, ([], 5, 1), ([4934325981852961], 61, 0), ([], 17, 0)⟩,
  ⟨9973, ([], 5, 1), ([850897], 59, 0), ([], 17, 0)⟩,
  ⟨10007, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨10009, ([], 17, 0), ([], 1609, 0), ([], 97, 0)⟩,
  ⟨10037, ([], 5, 1), ([], 769, 0), ([], 17, 0)⟩,
  ⟨10039, ([], 257, 0), ([], 17, 0), ([], 193, 0)⟩,
  ⟨10061, ([], 109, 0), ([8369], 3, 1), ([], 17, 0)⟩,
  ⟨10067, ([], 5, 1), ([742993], 7, 1), ([], 17, 0)⟩,
  ⟨10069, ([50692381], 13, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨10079, ([9857], 3, 1), ([], 17, 0), ([1996556288497, 998278144249], 5, 1)⟩,
  ⟨10091, ([], 89, 0), ([5184499405707481], 19, 1), ([], 17, 0)⟩,
  ⟨10093, ([], 5, 1), ([3089], 3, 1), ([], 17, 0)⟩,
  ⟨10099, ([50994901], 7, 1), ([], 1033, 0), ([], 113, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered9900 : Covered censusCheck 9900 10100 :=
  packedSound censusCheck 9900 200 38754640720732761707488198847298507346984335503574328110216953433830953627213550255510791681729614407982834135541635773648489735754738724671516672301932591
    rows9900 (by decide +kernel)

private def rows10100 : List Row := [
  ⟨10103, ([], 5, 1), ([2689], 5, 1), ([], 17, 0)⟩,
  ⟨10111, ([], 17, 0), ([2349209], 3, 1), ([484700737, 7459], 5, 1)⟩,
  ⟨10133, ([], 5, 1), ([72313], 19, 1), ([], 769, 0)⟩,
  ⟨10139, ([51399661], 1213, 0), ([5283850199030521], 7, 1), ([], 17, 0)⟩,
  ⟨10141, ([], 1361, 0), ([], 17, 0), ([7026175552827857], 3, 1)⟩,
  ⟨10151, ([51521401, 2887], 19, 1), ([], 17, 0), ([], 257, 0)⟩,
  ⟨10159, ([], 41, 0), ([], 409, 0), ([], 17, 0)⟩,
  ⟨10163, ([], 5, 1), ([5334057667895881], 19, 1), ([], 17, 0)⟩,
  ⟨10169, ([], 37, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨10177, ([], 5, 1), ([5363510095413121, 248851, 62213], 3, 1), ([], 17, 0)⟩,
  ⟨10181, ([], 37, 0), ([], 17, 0), ([80849], 3, 1)⟩,
  ⟨10193, ([], 5, 1), ([3049], 5, 1), ([], 17, 0)⟩,
  ⟨10211, ([], 101, 0), ([22369], 5, 1), ([], 17, 0)⟩,
  ⟨10223, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨10243, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨10247, ([], 5, 1), ([], 41, 0), ([23857], 79, 0)⟩,
  ⟨10253, ([], 5, 1), ([], 17, 0), ([], 1409, 0)⟩,
  ⟨10259, ([], 41, 0), ([], 17, 0), ([], 929, 0)⟩,
  ⟨10267, ([], 5, 1), ([], 1049, 0), ([61733158903974217707034582596721], 7, 1)⟩,
  ⟨10271, ([52746721], 7, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨10273, ([], 5, 1), ([222361], 7, 1), ([], 17, 2)⟩,
  ⟨10289, ([], 17, 0), ([5603542539258721], 61, 0), ([13313], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered10100 : Covered censusCheck 10100 10300 :=
  packedSound censusCheck 10100 200 193386399206290035442505793374995990307656578930451197947761604044131667348033864022809317157823813483107062610659121597087461975542031753430653390800241241
    rows10100 (by decide +kernel)

private def rows10300 : List Row := [
  ⟨10301, ([], 13, 0), ([], 113, 0), ([], 337, 0)⟩,
  ⟨10303, ([], 5, 1), ([], 73, 0), ([8274401], 3, 1)⟩,
  ⟨10313, ([], 5, 1), ([], 433, 0), ([], 17, 0)⟩,
  ⟨10321, ([53261521], 19, 1), ([], 17, 0), ([], 577, 0)⟩,
  ⟨10331, ([], 541, 0), ([2281], 7, 1), ([], 17, 0)⟩,
  ⟨10333, ([], 5, 1), ([], 241, 0), ([], 17, 0)⟩,
  ⟨10337, ([], 5, 1), ([], 281, 0), ([], 353, 0)⟩,
  ⟨10343, ([], 5, 1), ([5722108692783601], 7, 1), ([], 17, 0)⟩,
  ⟨10357, ([], 5, 1), ([5753152807483801], 19, 1), ([139537], 7, 1)⟩,
  ⟨10369, ([], 13, 0), ([2617], 7, 1), ([584942360081], 3, 1)⟩,
  ⟨10391, ([], 17, 0), ([140401, 70201], 11, 0), ([], 97, 0)⟩,
  ⟨10399, ([], 29, 0), ([22937], 3, 1), ([], 17, 0)⟩,
  ⟨10427, ([], 5, 1), ([5910272411592121], 7, 1), ([], 17, 0)⟩,
  ⟨10429, ([], 1229, 0), ([], 17, 0), ([62737742813617, 1011899077639], 5, 1)⟩,
  ⟨10433, ([], 5, 1), ([21817, 10909], 5, 1), ([], 17, 0)⟩,
  ⟨10453, ([], 5, 1), ([], 17, 0), ([345041], 3, 1)⟩,
  ⟨10457, ([], 5, 1), ([], 17, 0), ([], 577, 0)⟩,
  ⟨10459, ([], 17, 0), ([603217], 7, 1), ([2657], 3, 1)⟩,
  ⟨10463, ([], 5, 1), ([], 17, 0), ([71815767619073453890297691640961], 19, 1)⟩,
  ⟨10477, ([], 5, 1), ([], 929, 0), ([], 17, 0)⟩,
  ⟨10487, ([], 5, 1), ([], 17, 0), ([], 337, 0)⟩,
  ⟨10499, ([], 13, 0), ([], 41, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered10300 : Covered censusCheck 10300 10500 :=
  packedSound censusCheck 10300 200 5099683660722628817181426121193170823611518254102681677926143749535541591775571012065088915077576187865941756868551605892888988910562467514366083895944644
    rows10300 (by decide +kernel)

private def rows10500 : List Row := [
  ⟨10501, ([], 1873, 0), ([11369], 3, 1), ([], 17, 0)⟩,
  ⟨10513, ([], 5, 1), ([106801, 53401, 26701], 13, 2), ([], 17, 0)⟩,
  ⟨10529, ([55429921], 37, 0), ([], 2089, 0), ([], 17, 0)⟩,
  ⟨10531, ([], 829, 0), ([], 17, 0), ([4177], 2089, 0)⟩,
  ⟨10559, ([], 1009, 0), ([], 17, 2), ([], 401, 0)⟩,
  ⟨10567, ([], 5, 1), ([2617], 7, 1), ([], 17, 0)⟩,
  ⟨10589, ([56063461], 7, 1), ([], 17, 0), ([79033204403126966459307318569041], 19, 1)⟩,
  ⟨10597, ([], 5, 1), ([52289], 3, 1), ([], 17, 0)⟩,
  ⟨10601, ([56190601], 13, 0), ([], 257, 0), ([], 17, 0)⟩,
  ⟨10607, ([], 5, 1), ([], 73, 0), ([], 673, 0)⟩,
  ⟨10613, ([], 5, 1), ([6343408229110681], 67, 0), ([], 17, 0)⟩,
  ⟨10627, ([], 5, 1), ([], 17, 0), ([30097], 101, 0)⟩,
  ⟨10631, ([], 29, 0), ([6386552357910961, 3769], 5, 1), ([], 17, 0)⟩,
  ⟨10639, ([], 13, 0), ([], 953, 0), ([], 17, 0)⟩,
  ⟨10651, ([], 41, 0), ([], 17, 0), ([2776817], 3, 1)⟩,
  ⟨10657, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨10663, ([], 5, 1), ([], 41, 0), ([4337], 3, 1)⟩,
  ⟨10667, ([], 5, 1), ([], 17, 0), ([], 977, 0)⟩,
  ⟨10687, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨10691, ([], 13, 0), ([], 17, 0), ([480929], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered10500 : Covered censusCheck 10500 10700 :=
  packedSound censusCheck 10500 200 927131272082692967249275129423258091048843590920691134399093659325962383699463724798690872301657985958727903250675818238823014866960456826248708965337397959
    rows10500 (by decide +kernel)

private def rows10700 : List Row := [
  ⟨10709, ([], 449, 0), ([], 73, 0), ([], 769, 0)⟩,
  ⟨10711, ([57362761, 28681381, 3637], 17, 0), ([6580972584360721, 3290486292180361], 11, 0), ([13700748337, 33347], 3, 1)⟩,
  ⟨10723, ([], 5, 1), ([6610513984143721, 29389], 5, 1), ([2417], 3, 1)⟩,
  ⟨10729, ([], 53, 0), ([], 17, 0), ([162881], 3, 1)⟩,
  ⟨10733, ([], 5, 1), ([], 593, 0), ([], 17, 2)⟩,
  ⟨10739, ([57663061], 19, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨10753, ([], 5, 1), ([], 17, 0), ([943629890113], 211, 0)⟩,
  ⟨10771, ([], 29, 0), ([8273], 3, 1), ([], 17, 0)⟩,
  ⟨10781, ([], 241, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨10789, ([], 53, 0), ([], 761, 0), ([], 17, 0)⟩,
  ⟨10799, ([], 17, 0), ([], 193, 0), ([], 977, 0)⟩,
  ⟨10831, ([], 73, 0), ([], 17, 0), ([106129], 5, 1)⟩,
  ⟨10837, ([], 5, 1), ([], 17, 0), ([], 97, 2)⟩,
  ⟨10847, ([], 5, 1), ([91129], 5, 1), ([12497], 3, 1)⟩,
  ⟨10853, ([], 5, 1), ([], 241, 0), ([], 17, 0)⟩,
  ⟨10859, ([], 17, 0), ([21720233], 3, 1), ([14897], 3, 1)⟩,
  ⟨10861, ([], 157, 0), ([], 17, 0), ([], 1873, 0)⟩,
  ⟨10867, ([], 5, 1), ([], 73, 0), ([7121], 3, 1)⟩,
  ⟨10883, ([], 5, 1), ([7013979965208361, 7591], 13, 0), ([], 17, 0)⟩,
  ⟨10889, ([], 13, 0), ([], 17, 0), ([], 241, 0)⟩,
  ⟨10891, ([59306941], 19, 1), ([], 1097, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered10700 : Covered censusCheck 10700 10900 :=
  packedSound censusCheck 10700 200 207869312020289844513549196655774776709566250744229351520709982612884975134894821514982486612797179699950589538753660385135427364550300757654317276564241452
    rows10700 (by decide +kernel)

private def rows10900 : List Row := [
  ⟨10903, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨10909, ([], 37, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨10937, ([], 5, 1), ([7154229253842481], 7, 1), ([], 17, 0)⟩,
  ⟨10939, ([], 97, 0), ([], 17, 0), ([], 929, 0)⟩,
  ⟨10949, ([59940301], 79, 0), ([36473], 3, 1), ([], 97, 0)⟩,
  ⟨10957, ([], 5, 1), ([], 17, 0), ([3697], 43, 2)⟩,
  ⟨10973, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨10979, ([], 29, 0), ([], 113, 0), ([], 17, 0)⟩,
  ⟨10987, ([], 5, 1), ([], 257, 0), ([], 17, 0)⟩,
  ⟨10993, ([], 5, 1), ([281833], 7, 1), ([], 17, 0)⟩,
  ⟨11003, ([], 5, 1), ([7649], 3, 1), ([], 113, 0)⟩,
  ⟨11027, ([], 5, 1), ([529419377], 3, 1), ([], 17, 0)⟩,
  ⟨11047, ([], 5, 1), ([], 257, 0), ([], 17, 2)⟩,
  ⟨11057, ([], 5, 1), ([69737], 3, 1), ([], 17, 2)⟩,
  ⟨11059, ([], 113, 2), ([], 17, 0), ([], 257, 0)⟩,
  ⟨11069, ([], 37, 2), ([], 17, 0), ([342104801], 3, 1)⟩,
  ⟨11071, ([], 13, 0), ([586801], 181, 0), ([1357865401169], 3, 1)⟩,
  ⟨11083, ([], 5, 1), ([2441], 3, 1), ([], 257, 0)⟩,
  ⟨11087, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨11093, ([], 5, 1), ([], 17, 0), ([2417], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered10900 : Covered censusCheck 10900 11100 :=
  packedSound censusCheck 10900 200 719635893365117579190347147421924175155619416355346145892505436993832908008598928706849561745888799206327847975037575622022230496549451256926355397143794684
    rows10900 (by decide +kernel)

private def rows11100 : List Row := [
  ⟨11113, ([], 5, 1), ([], 89, 0), ([], 17, 2)⟩,
  ⟨11117, ([], 5, 1), ([7636958436180361], 19, 1), ([], 1153, 0)⟩,
  ⟨11119, ([], 29, 0), ([7642455616764961], 7, 1), ([116814255708444585590143001133121], 43, 0)⟩,
  ⟨11131, ([], 17, 0), ([7675501048251961, 12613], 7, 1), ([500177], 3, 1)⟩,
  ⟨11149, ([], 13, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨11159, ([], 13, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨11161, ([], 41, 0), ([], 17, 2), ([], 337, 0)⟩,
  ⟨11171, ([62395621], 79, 0), ([], 17, 0), ([3766417], 17, 0)⟩,
  ⟨11173, ([], 5, 1), ([], 1913, 0), ([], 97, 0)⟩,
  ⟨11177, ([], 5, 1), ([], 17, 0), ([14076001, 7038001], 1493, 0)⟩,
  ⟨11197, ([], 5, 1), ([7859170618275241], 7, 1), ([], 17, 0)⟩,
  ⟨11213, ([], 5, 1), ([4721], 3, 1), ([], 17, 0)⟩,
  ⟨11239, ([63157561], 13, 0), ([], 17, 0), ([5281], 19, 1)⟩,
  ⟨11243, ([], 5, 1), ([7481], 3, 1), ([], 17, 0)⟩,
  ⟨11251, ([5897], 3, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨11257, ([], 5, 1), ([105769], 5, 1), ([], 17, 0)⟩,
  ⟨11261, ([63405061], 7, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨11273, ([], 5, 1), ([], 17, 0), ([130402542887696297468147903732641], 19, 1)⟩,
  ⟨11279, ([], 13, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨11287, ([], 5, 1), ([8114917417192081], 7, 1), ([46528529], 19, 1)⟩,
  ⟨11299, ([63833701, 31916851], 11, 0), ([], 97, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered11100 : Covered censusCheck 11100 11300 :=
  packedSound censusCheck 11100 200 19471064395391825755004810479060689791740693534523740158664856451394312378291973077226303699266012866063453086139680593590085549573601418639752813161150913
    rows11100 (by decide +kernel)

private def rows11300 : List Row := [
  ⟨11311, ([], 1097, 0), ([], 937, 0), ([], 17, 2)⟩,
  ⟨11317, ([], 5, 1), ([], 449, 0), ([], 17, 0)⟩,
  ⟨11321, ([10301], 3, 1), ([], 1129, 0), ([], 977, 0)⟩,
  ⟨11329, ([64173121], 13, 0), ([], 281, 0), ([], 17, 0)⟩,
  ⟨11351, ([], 29, 0), ([8300542910365201], 7, 1), ([], 17, 0)⟩,
  ⟨11353, ([], 5, 1), ([], 761, 0), ([], 17, 0)⟩,
  ⟨11369, ([], 17, 0), ([], 113, 0), ([], 577, 0)⟩,
  ⟨11383, ([], 5, 1), ([26393], 3, 1), ([], 17, 0)⟩,
  ⟨11393, ([], 5, 1), ([], 313, 0), ([], 17, 0)⟩,
  ⟨11399, ([], 1877, 0), ([], 17, 0), ([], 337, 0)⟩,
  ⟨11411, ([], 17, 0), ([198953], 3, 1), ([], 2017, 0)⟩,
  ⟨11423, ([], 5, 1), ([56524249], 5, 1), ([], 1777, 0)⟩,
  ⟨11437, ([], 5, 1), ([3169], 5, 1), ([], 193, 0)⟩,
  ⟨11443, ([], 5, 1), ([], 17, 0), ([146990473147828802628382415178001], 7, 1)⟩,
  ⟨11447, ([], 5, 1), ([8584929550524241], 103, 0), ([], 17, 0)⟩,
  ⟨11467, ([], 5, 1), ([], 17, 0), ([149474980143465964027178430867121, 74737490071732982013589215433561], 11, 0)⟩,
  ⟨11471, ([], 13, 0), ([], 73, 0), ([149892617121181849949731644492481], 7, 1)⟩,
  ⟨11483, ([], 5, 1), ([], 17, 0), ([], 1297, 0)⟩,
  ⟨11489, ([], 41, 0), ([9697], 13, 0), ([], 17, 0)⟩,
  ⟨11491, ([4457], 3, 1), ([2129], 3, 1), ([], 113, 0)⟩,
  ⟨11497, ([], 5, 1), ([], 977, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered11300 : Covered censusCheck 11300 11500 :=
  packedSound censusCheck 11300 200 178901198818636691626826503280326260139544113258762097403985824730898703278704631886852684005592803261881066489131316896618210285295831314834568084485440614
    rows11300 (by decide +kernel)

private def rows11500 : List Row := [
  ⟨11503, ([], 5, 1), ([8754160071371041], 37, 0), ([], 17, 0)⟩,
  ⟨11519, ([66343681, 33171841], 11, 0), ([2031937], 263, 0), ([], 17, 0)⟩,
  ⟨11527, ([], 5, 1), ([3617], 3, 1), ([], 1777, 0)⟩,
  ⟨11549, ([], 13, 0), ([], 137, 0), ([], 17, 0)⟩,
  ⟨11551, ([66712801], 13, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨11579, ([], 61, 0), ([], 17, 0), ([2113], 7, 1)⟩,
  ⟨11587, ([], 5, 1), ([], 1697, 0), ([], 17, 0)⟩,
  ⟨11593, ([], 5, 1), ([], 97, 0), ([163131072425640003473315666647201], 37, 0)⟩,
  ⟨11597, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨11617, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨11621, ([67523821], 349, 0), ([], 113, 0), ([], 17, 0)⟩,
  ⟨11633, ([], 5, 1), ([9156656377851361], 43, 0), ([], 17, 0)⟩,
  ⟨11657, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨11677, ([], 5, 1), ([], 17, 0), ([10179569], 3, 1)⟩,
  ⟨11681, ([6701], 3, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨11689, ([], 1373, 0), ([115553], 3, 1), ([], 17, 0)⟩,
  ⟨11699, ([], 29, 0), ([], 41, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered11500 : Covered censusCheck 11500 11700 :=
  packedSound censusCheck 11500 200 5103195227775429153328124582668793847305257355367079635770416370610705679632945957014555843546233080643081805455287593131934292439255882415138402337162776
    rows11500 (by decide +kernel)

private def rows11700 : List Row := [
  ⟨11701, ([], 61, 0), ([95352833], 3, 1), ([], 17, 0)⟩,
  ⟨11717, ([], 5, 1), ([9424009690635961], 397, 0), ([], 113, 0)⟩,
  ⟨11719, ([68667481], 19, 1), ([], 353, 0), ([], 17, 0)⟩,
  ⟨11731, ([], 13, 2), ([], 73, 0), ([7224576113], 3, 1)⟩,
  ⟨11743, ([], 5, 1), ([], 73, 0), ([31665987809], 3, 1)⟩,
  ⟨11777, ([], 5, 1), ([], 521, 0), ([63581802698257], 13, 0)⟩,
  ⟨11779, ([69372421], 7, 1), ([], 17, 0), ([18433], 13, 0)⟩,
  ⟨11783, ([], 5, 1), ([], 17, 0), ([42134501828417], 3, 1)⟩,
  ⟨11789, ([], 53, 0), ([], 17, 0), ([90237713], 3, 1)⟩,
  ⟨11801, ([], 229, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨11807, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨11813, ([], 5, 1), ([], 17, 0), ([83459329], 5, 1)⟩,
  ⟨11821, ([69868021], 7, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨11827, ([], 5, 1), ([9782917510664521], 7, 1), ([], 17, 0)⟩,
  ⟨11831, ([69986281, 1128811], 41, 0), ([9796158916449361], 103, 0), ([], 401, 0)⟩,
  ⟨11833, ([], 5, 1), ([51217, 25609], 5, 1), ([63073], 11, 0)⟩,
  ⟨11839, ([3821], 3, 1), ([], 241, 0), ([], 17, 0)⟩,
  ⟨11863, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨11867, ([], 5, 1), ([], 97, 0), ([87302737, 43651369], 5, 1)⟩,
  ⟨11887, ([], 5, 1), ([], 41, 0), ([6257], 3, 1)⟩,
  ⟨11897, ([], 5, 1), ([], 1489, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered11700 : Covered censusCheck 11700 11900 :=
  packedSound censusCheck 11700 200 3572875412402538315413514234260529121936457734830687822648311806847025355095467191009918198013495815353124255714455780007774318931653345929731820255015375294
    rows11700 (by decide +kernel)

private def rows11900 : List Row := [
  ⟨11903, ([], 5, 1), ([10036810828112641], 7, 1), ([], 17, 0)⟩,
  ⟨11909, ([], 97, 0), ([], 17, 0), ([20593], 7, 1)⟩,
  ⟨11923, ([], 5, 1), ([], 193, 0), ([], 17, 0)⟩,
  ⟨11927, ([], 5, 1), ([], 409, 0), ([], 17, 0)⟩,
  ⟨11933, ([], 5, 1), ([4001], 3, 1), ([202049], 3, 1)⟩,
  ⟨11939, ([], 13, 0), ([280566073, 2957], 3, 1), ([], 17, 0)⟩,
  ⟨11941, ([2633], 3, 1), ([], 1553, 0), ([], 17, 0)⟩,
  ⟨11953, ([], 5, 1), ([], 17, 0), ([], 353, 0)⟩,
  ⟨11959, ([71508841, 35754421], 11, 0), ([], 17, 2), ([4846730329313], 3, 1)⟩,
  ⟨11969, ([71628481, 35814241, 17907121], 227, 0), ([], 41, 0), ([], 193, 0)⟩,
  ⟨11971, ([], 277, 0), ([], 1433, 0), ([], 17, 0)⟩,
  ⟨11981, ([], 13, 0), ([], 97, 0), ([1216807507245697], 67, 0)⟩,
  ⟨11987, ([], 5, 1), ([], 17, 0), ([98406593], 3, 1)⟩,
  ⟨12007, ([], 5, 1), ([59417], 3, 1), ([], 17, 2)⟩,
  ⟨12011, ([72132061, 36066031], 163, 0), ([], 17, 0), ([2753], 3, 1)⟩,
  ⟨12037, ([], 5, 1), ([10496464624609081], 7, 1), ([], 929, 0)⟩,
  ⟨12041, ([], 1033, 0), ([], 761, 0), ([], 17, 0)⟩,
  ⟨12043, ([], 5, 1), ([27040121], 3, 1), ([], 17, 0)⟩,
  ⟨12049, ([], 17, 0), ([98897], 3, 1), ([], 113, 0)⟩,
  ⟨12071, ([72854521], 13, 0), ([49522073], 3, 1), ([], 257, 0)⟩,
  ⟨12073, ([], 5, 1), ([], 113, 0), ([], 17, 2)⟩,
  ⟨12097, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered11900 : Covered censusCheck 11900 12100 :=
  packedSound censusCheck 11900 200 178903780067603242141772712308307876888908595187279425828078082534968433965055606570164938999541329602609950523832302229686281967490124118892434007076242979
    rows11900 (by decide +kernel)

private def rows12100 : List Row := [
  ⟨12101, ([4649], 3, 1), ([10721487611254201], 19, 1), ([], 17, 0)⟩,
  ⟨12107, ([], 5, 1), ([9041], 3, 1), ([], 17, 0)⟩,
  ⟨12109, ([73313941], 13, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨12113, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨12119, ([73435081], 7, 1), ([], 17, 0), ([232650659581349122471194596889121], 7, 1)⟩,
  ⟨12143, ([], 5, 1), ([], 257, 0), ([], 17, 0)⟩,
  ⟨12149, ([], 709, 0), ([10892614469218201], 7, 1), ([], 17, 0)⟩,
  ⟨12157, ([], 5, 1), ([], 17, 0), ([4129], 5, 1)⟩,
  ⟨12161, ([73944961], 7, 1), ([1600508729], 3, 1), ([], 17, 0)⟩,
  ⟨12163, ([], 5, 1), ([], 17, 0), ([], 401, 0)⟩,
  ⟨12197, ([], 5, 1), ([], 17, 0), ([3436481], 3, 1)⟩,
  ⟨12203, ([], 5, 1), ([], 137, 0), ([], 17, 2)⟩,
  ⟨12211, ([], 61, 0), ([18693601], 587, 0), ([], 17, 0)⟩,
  ⟨12227, ([], 5, 1), ([4441, 2221], 11, 0), ([134161], 7, 1)⟩,
  ⟨12239, ([74896561], 13, 0), ([], 353, 0), ([], 113, 0)⟩,
  ⟨12241, ([], 13, 0), ([], 569, 0), ([1204746855553], 11, 0)⟩,
  ⟨12251, ([], 13, 0), ([11263053934587001], 37, 0), ([], 17, 0)⟩,
  ⟨12253, ([], 5, 1), ([95182673], 3, 1), ([859683457, 429841729], 5, 1)⟩,
  ⟨12263, ([], 5, 1), ([555097, 277549], 5, 1), ([], 17, 0)⟩,
  ⟨12269, ([], 521, 0), ([], 97, 0), ([], 17, 2)⟩,
  ⟨12277, ([], 5, 1), ([42961, 21481], 23, 0), ([], 17, 0)⟩,
  ⟨12281, ([75411481], 73, 0), ([26641], 7, 1), ([], 17, 0)⟩,
  ⟨12289, ([], 181, 0), ([], 17, 0), ([39546977], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered12100 : Covered censusCheck 12100 12300 :=
  packedSound censusCheck 12100 200 541023869416284172670259548710145186500256285636994226357127020867082732692448104205351829999340530592835920455910759560280837744218885680467399072107530433
    rows12100 (by decide +kernel)

private def rows12300 : List Row := [
  ⟨12301, ([75657301], 7, 1), ([], 409, 0), ([], 17, 0)⟩,
  ⟨12323, ([], 5, 1), ([], 17, 0), ([], 337, 0)⟩,
  ⟨12329, ([], 13, 0), ([11552644640993041], 19, 1), ([1631846449], 5, 1)⟩,
  ⟨12343, ([], 5, 1), ([], 193, 0), ([], 449, 0)⟩,
  ⟨12347, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨12373, ([], 5, 1), ([8929], 19, 1), ([], 17, 0)⟩,
  ⟨12377, ([], 5, 1), ([10476929], 3, 1), ([525361, 262681], 7, 1)⟩,
  ⟨12379, ([], 53, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨12391, ([], 41, 0), ([], 17, 0), ([], 353, 0)⟩,
  ⟨12401, ([], 37, 0), ([], 17, 0), ([], 401, 0)⟩,
  ⟨12409, ([76991641], 7, 1), ([], 41, 0), ([10753], 19, 1)⟩,
  ⟨12413, ([], 5, 1), ([21433], 7, 1), ([], 17, 0)⟩,
  ⟨12421, ([77140621], 13, 0), ([19761697], 11, 0), ([], 17, 0)⟩,
  ⟨12433, ([], 5, 1), ([11947409209750561, 2990677], 191, 0), ([], 17, 0)⟩,
  ⟨12437, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨12451, ([], 401, 0), ([20297], 3, 1), ([], 17, 0)⟩,
  ⟨12457, ([], 5, 1), ([], 137, 0), ([], 1217, 0)⟩,
  ⟨12473, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨12479, ([77862721], 19, 1), ([], 617, 0), ([6481], 7, 1)⟩,
  ⟨12487, ([], 5, 1), ([], 17, 0), ([295552677479218841211757669515361, 210901], 17, 0)⟩,
  ⟨12491, ([], 17, 0), ([], 41, 0), ([128993], 3, 1)⟩,
  ⟨12497, ([], 5, 1), ([], 17, 0), ([297451499708321153704719578153281], 7, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered12300 : Covered censusCheck 12300 12500 :=
  packedSound censusCheck 12300 200 1607878405645962198456416005093683045119675713216818903147794930764367139021797803099346297110946093618258836668148208966009083674110110412226472930578298252
    rows12300 (by decide +kernel)

private def rows12500 : List Row := [
  ⟨12503, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨12511, ([], 13, 0), ([], 881, 0), ([1243393, 621697], 7, 1)⟩,
  ⟨12517, ([], 5, 1), ([], 1609, 0), ([], 17, 0)⟩,
  ⟨12527, ([], 5, 1), ([], 17, 0), ([], 1153, 0)⟩,
  ⟨12539, ([78613261], 7, 1), ([12360089452881721], 37, 0), ([], 17, 0)⟩,
  ⟨12541, ([], 1733, 0), ([5881], 17, 0), ([], 17, 0)⟩,
  ⟨12547, ([], 5, 1), ([], 521, 0), ([], 593, 0)⟩,
  ⟨12553, ([], 5, 1), ([], 881, 0), ([], 17, 0)⟩,
  ⟨12569, ([], 29, 0), ([12478802442808561], 7, 1), ([], 17, 0)⟩,
  ⟨12577, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨12583, ([], 5, 1), ([12534493537154161], 7, 1), ([], 17, 0)⟩,
  ⟨12589, ([], 13, 0), ([], 17, 0), ([3217], 1609, 0)⟩,
  ⟨12601, ([], 17, 0), ([], 41, 2), ([], 257, 0)⟩,
  ⟨12611, ([], 37, 0), ([43457], 3, 1), ([], 17, 0)⟩,
  ⟨12613, ([], 5, 1), ([], 409, 0), ([6577], 11, 0)⟩,
  ⟨12619, ([], 41, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨12637, ([], 5, 1), ([12751049928712681], 19, 1), ([], 17, 0)⟩,
  ⟨12641, ([], 13, 0), ([29619497], 3, 1), ([], 17, 2)⟩,
  ⟨12647, ([], 5, 1), ([1030297, 515149], 5, 1), ([], 241, 0)⟩,
  ⟨12653, ([], 5, 1), ([12815750282165641], 7, 1), ([], 17, 0)⟩,
  ⟨12659, ([], 421, 0), ([12840076280289481], 7, 1), ([], 17, 0)⟩,
  ⟨12671, ([], 113, 0), ([2318153], 3, 1), ([], 17, 0)⟩,
  ⟨12689, ([], 157, 0), ([8616112513], 19, 1), ([], 17, 0)⟩,
  ⟨12697, ([], 5, 1), ([], 17, 0), ([], 241, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered12500 : Covered censusCheck 12500 12700 :=
  packedSound censusCheck 12500 200 178901484765508828826570755846657608269347668069548932988631159917829299727875400669560662943596672112361483324885239828518072826571968722670414332642701172
    rows12500 (by decide +kernel)

private def rows12700 : List Row := [
  ⟨12703, ([], 5, 1), ([13019526703515841], 67, 0), ([], 673, 0)⟩,
  ⟨12713, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨12721, ([], 881, 0), ([], 337, 0), ([], 17, 0)⟩,
  ⟨12739, ([], 521, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨12743, ([], 5, 1), ([], 241, 0), ([], 17, 0)⟩,
  ⟨12757, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨12763, ([], 5, 1), ([4350889], 5, 1), ([10435409], 3, 1)⟩,
  ⟨12781, ([81676981], 37, 0), ([], 193, 0), ([], 17, 2)⟩,
  ⟨12791, ([], 197, 0), ([14053393], 83, 0), ([], 17, 2)⟩,
  ⟨12799, ([], 61, 0), ([], 17, 0), ([22193], 3, 1)⟩,
  ⟨12809, ([82035241], 349, 0), ([], 17, 0), ([], 113, 0)⟩,
  ⟨12821, ([], 61, 0), ([4801], 7, 1), ([], 17, 0)⟩,
  ⟨12823, ([], 5, 1), ([13518502117695121], 19, 1), ([], 17, 0)⟩,
  ⟨12829, ([], 109, 0), ([515969], 3, 1), ([], 17, 0)⟩,
  ⟨12841, ([], 137, 0), ([5081], 3, 1), ([], 17, 0)⟩,
  ⟨12853, ([], 5, 1), ([], 89, 0), ([], 1153, 0)⟩,
  ⟨12889, ([], 677, 0), ([555593], 3, 1), ([], 17, 0)⟩,
  ⟨12893, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨12899, ([], 17, 0), ([], 73, 0), ([], 241, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered12700 : Covered censusCheck 12700 12900 :=
  packedSound censusCheck 12700 200 5089088386320296290651338215698706757300738763492754624569643636282361396023729659805663010715172959073026471295633525584167035389305879835458261060159140
    rows12700 (by decide +kernel)

private def rows12900 : List Row := [
  ⟨12907, ([], 5, 1), ([], 1553, 0), ([], 1217, 0)⟩,
  ⟨12911, ([], 653, 0), ([], 17, 0), ([77137, 38569], 19, 1)⟩,
  ⟨12917, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨12919, ([], 37, 0), ([], 137, 2), ([], 97, 0)⟩,
  ⟨12923, ([], 5, 1), ([74017], 7, 1), ([], 17, 0)⟩,
  ⟨12941, ([], 17, 0), ([14023013533204681], 19, 1), ([393289817104883233863848614214161], 7, 1)⟩,
  ⟨12953, ([], 5, 1), ([], 41, 0), ([], 113, 0)⟩,
  ⟨12959, ([], 233, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨12967, ([], 5, 1), ([6113], 3, 1), ([6345375761], 3, 1)⟩,
  ⟨12973, ([], 5, 1), ([], 17, 0), ([197159852993], 3, 1)⟩,
  ⟨12979, ([], 13, 0), ([], 17, 0), ([], 257, 0)⟩,
  ⟨12983, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨13001, ([], 17, 0), ([41770457], 3, 1), ([], 353, 0)⟩,
  ⟨13003, ([], 5, 1), ([], 17, 0), ([408618951162712493385112927727281, 17734033], 1103, 0)⟩,
  ⟨13007, ([], 5, 1), ([], 17, 0), ([192372317393], 3, 1)⟩,
  ⟨13009, ([], 17, 0), ([53777], 3, 1), ([8273], 3, 1)⟩,
  ⟨13033, ([], 5, 1), ([], 769, 0), ([], 17, 0)⟩,
  ⟨13037, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨13043, ([], 5, 1), ([], 257, 0), ([], 113, 0)⟩,
  ⟨13049, ([], 89, 0), ([], 1049, 0), ([], 17, 0)⟩,
  ⟨13063, ([], 5, 1), ([42737], 3, 1), ([], 17, 0)⟩,
  ⟨13093, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨13099, ([], 13, 0), ([], 17, 0), ([], 257, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered12900 : Covered censusCheck 12900 13100 :=
  packedSound censusCheck 12900 200 14615023311951391632229758618020707181378873968429553385433044881477473979973537950870306212358360347005893849352338069491440052312377244915360530778301880
    rows12900 (by decide +kernel)

private def rows13100 : List Row := [
  ⟨13103, ([], 5, 1), ([], 257, 0), ([], 97, 0)⟩,
  ⟨13109, ([], 13, 0), ([], 17, 0), ([], 257, 0)⟩,
  ⟨13121, ([], 53, 0), ([14819643154765441], 7, 1), ([], 17, 0)⟩,
  ⟨13127, ([], 5, 1), ([10193], 3, 1), ([], 17, 0)⟩,
  ⟨13147, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨13151, ([], 13, 0), ([], 313, 0), ([], 17, 0)⟩,
  ⟨13159, ([], 373, 0), ([], 97, 0), ([449524223716895131919220223457761, 2521], 13, 0)⟩,
  ⟨13163, ([], 5, 1), ([], 569, 0), ([], 17, 2)⟩,
  ⟨13171, ([], 17, 0), ([], 257, 0), ([10433], 3, 1)⟩,
  ⟨13177, ([], 5, 1), ([], 17, 0), ([8869805761], 239, 0)⟩,
  ⟨13183, ([], 5, 1), ([], 17, 0), ([], 337, 0)⟩,
  ⟨13187, ([], 5, 1), ([84089], 3, 1), ([], 17, 0)⟩,
  ⟨13217, ([], 5, 1), ([], 17, 0), ([2491729], 5, 1)⟩,
  ⟨13219, ([3593], 3, 1), ([621473], 3, 1), ([], 17, 2)⟩,
  ⟨13229, ([], 13, 0), ([], 41, 0), ([], 17, 2)⟩,
  ⟨13241, ([], 29, 0), ([], 17, 0), ([], 449, 0)⟩,
  ⟨13249, ([87768001], 7, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨13259, ([], 73, 0), ([31242049], 5, 1), ([53875937], 3, 1)⟩,
  ⟨13267, ([], 5, 1), ([], 281, 0), ([], 17, 0)⟩,
  ⟨13291, ([], 13, 0), ([5521], 11, 0), ([], 17, 0)⟩,
  ⟨13297, ([], 5, 1), ([2417], 3, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered13100 : Covered censusCheck 13100 13300 :=
  packedSound censusCheck 13100 200 178901260645502756473071920032549320921905499173877538495752974243846632003510659906500697338929561588935035072067474656525994768831269990083964886093620076
    rows13100 (by decide +kernel)

private def rows13300 : List Row := [
  ⟨13309, ([], 61, 0), ([], 17, 0), ([45841, 22921], 73, 0)⟩,
  ⟨13313, ([], 5, 1), ([], 17, 0), ([54888193], 919, 0)⟩,
  ⟨13327, ([], 5, 1), ([2441], 3, 1), ([53201], 3, 1)⟩,
  ⟨13331, ([], 109, 0), ([], 401, 0), ([], 17, 0)⟩,
  ⟨13337, ([], 5, 1), ([], 17, 0), ([2420849], 3, 1)⟩,
  ⟨13339, ([88964461, 44482231, 5560279], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨13367, ([], 5, 1), ([15962679596001361], 7, 1), ([], 17, 0)⟩,
  ⟨13381, ([], 29, 0), ([], 17, 0), ([], 193, 0)⟩,
  ⟨13397, ([], 5, 1), ([1723769], 3, 1), ([145303679569], 5, 1)⟩,
  ⟨13399, ([3677], 3, 1), ([], 281, 0), ([], 17, 0)⟩,
  ⟨13411, ([], 13, 0), ([], 17, 0), ([2078483249], 3, 1)⟩,
  ⟨13417, ([], 5, 1), ([], 233, 0), ([525065353836587316202639679711521], 7, 1)⟩,
  ⟨13421, ([], 13, 2), ([], 17, 0), ([], 337, 0)⟩,
  ⟨13441, ([], 1777, 0), ([44753], 3, 1), ([], 17, 0)⟩,
  ⟨13451, ([], 17, 0), ([], 41, 0), ([296196290951201], 3, 1)⟩,
  ⟨13457, ([], 5, 1), ([], 577, 0), ([], 17, 0)⟩,
  ⟨13463, ([], 5, 1), ([553073], 3, 1), ([], 353, 0)⟩,
  ⟨13469, ([90706981, 45353491, 11338373], 3, 1), ([16455512622854761], 19, 1), ([], 17, 0)⟩,
  ⟨13477, ([], 5, 1), ([16494642902380921, 56231701], 43, 0), ([], 641, 0)⟩,
  ⟨13487, ([], 5, 1), ([8081], 3, 1), ([], 17, 0)⟩,
  ⟨13499, ([], 13, 0), ([23421217, 2777], 3, 1), ([300017], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered13300 : Covered censusCheck 13300 13500 :=
  packedSound censusCheck 13300 200 5180789471744165583528461769693435179940371030326908954213753359523204538669061817771638754959365998612172648477683894791694948900126289944828062662983082
    rows13300 (by decide +kernel)

private def rows13500 : List Row := [
  ⟨13513, ([], 5, 1), ([], 17, 0), ([], 193, 0)⟩,
  ⟨13523, ([], 5, 1), ([], 17, 0), ([559183552204844930587099513130641, 1217290041283], 53, 0)⟩,
  ⟨13537, ([], 5, 1), ([16790348869318081, 15541], 19, 1), ([], 17, 0)⟩,
  ⟨13553, ([], 5, 1), ([], 137, 0), ([], 97, 0)⟩,
  ⟨13567, ([], 5, 1), ([7369], 5, 1), ([32353], 7, 1)⟩,
  ⟨13577, ([], 5, 1), ([], 281, 0), ([], 17, 0)⟩,
  ⟨13591, ([], 53, 0), ([], 17, 0), ([], 433, 0)⟩,
  ⟨13597, ([], 5, 1), ([17090013057185641], 7, 1), ([], 17, 0)⟩,
  ⟨13613, ([], 5, 1), ([], 97, 0), ([], 257, 0)⟩,
  ⟨13619, ([], 13, 2), ([], 17, 0), ([], 257, 0)⟩,
  ⟨13627, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨13633, ([], 5, 1), ([17271726138399361], 7, 1), ([], 113, 0)⟩,
  ⟨13649, ([93147601], 727, 0), ([], 17, 0), ([222161], 3, 1)⟩,
  ⟨13669, ([], 337, 0), ([], 89, 0), ([], 97, 0)⟩,
  ⟨13679, ([], 1093, 0), ([], 401, 0), ([], 17, 0)⟩,
  ⟨13681, ([], 13, 0), ([], 2017, 0), ([], 1889, 0)⟩,
  ⟨13687, ([], 5, 1), ([], 17, 0), ([121373953], 13, 0)⟩,
  ⟨13691, ([6481], 7, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨13693, ([], 5, 1), ([], 17, 2), ([], 241, 0)⟩,
  ⟨13697, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered13500 : Covered censusCheck 13500 13700 :=
  packedSound censusCheck 13500 200 536040583806898078595257663119531278134714779503688645825674369438792299099329289861417785957615589049948045472213233384406304779011077674530087841927152740
    rows13500 (by decide +kernel)

private def rows13700 : List Row := [
  ⟨13709, ([], 881, 0), ([], 281, 0), ([], 17, 0)⟩,
  ⟨13711, ([4621, 2311], 17, 2), ([], 17, 0), ([], 641, 0)⟩,
  ⟨13721, ([], 37, 0), ([], 17, 0), ([], 113, 0)⟩,
  ⟨13723, ([], 5, 1), ([3898001], 3, 1), ([5798257], 17, 0)⟩,
  ⟨13729, ([], 29, 0), ([], 241, 0), ([], 17, 0)⟩,
  ⟨13751, ([], 73, 0), ([], 17, 0), ([], 113, 0)⟩,
  ⟨13757, ([], 5, 1), ([14449], 5, 1), ([1669182910849], 19, 1)⟩,
  ⟨13759, ([], 13, 2), ([], 233, 0), ([], 17, 0)⟩,
  ⟨13763, ([], 5, 1), ([2012033], 3, 1), ([], 17, 0)⟩,
  ⟨13781, ([], 521, 0), ([3257], 3, 1), ([], 17, 0)⟩,
  ⟨13789, ([95068261, 2203], 19, 1), ([], 17, 0), ([3457], 19, 1)⟩,
  ⟨13799, ([95206201], 7, 1), ([4513], 37, 0), ([], 17, 0)⟩,
  ⟨13807, ([], 5, 1), ([], 73, 0), ([], 17, 2)⟩,
  ⟨13829, ([], 89, 0), ([], 17, 0), ([5389361], 3, 1)⟩,
  ⟨13831, ([4969], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨13841, ([95786641], 7, 1), ([37489], 5, 1), ([], 17, 0)⟩,
  ⟨13859, ([], 17, 0), ([9569969], 3, 1), ([], 97, 0)⟩,
  ⟨13873, ([], 5, 1), ([18520450627348321, 174901], 7, 1), ([58417, 29209], 5, 1)⟩,
  ⟨13877, ([], 5, 1), ([], 881, 0), ([], 17, 0)⟩,
  ⟨13879, ([], 13, 0), ([], 1009, 0), ([], 17, 0)⟩,
  ⟨13883, ([], 5, 1), ([], 233, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered13700 : Covered censusCheck 13700 13900 :=
  packedSound censusCheck 13700 200 203042166449929733311085813817344697000144238640135906442592719593665587274386183374227264853942814662024274950396047097364429505722535018127859292620682622
    rows13700 (by decide +kernel)

private def rows13900 : List Row := [
  ⟨13901, ([], 149, 0), ([178289], 3, 1), ([], 17, 0)⟩,
  ⟨13903, ([], 5, 1), ([20897], 3, 1), ([], 17, 0)⟩,
  ⟨13907, ([], 5, 1), ([1143113], 3, 1), ([4673], 19, 1)⟩,
  ⟨13913, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨13921, ([96897121], 7, 1), ([], 17, 0), ([4993], 11, 0)⟩,
  ⟨13931, ([], 13, 0), ([], 17, 0), ([709297357905292617854243306230321], 61, 0)⟩,
  ⟨13933, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨13963, ([], 5, 1), ([19005747554653081], 19, 1), ([], 17, 0)⟩,
  ⟨13967, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨13997, ([], 5, 1), ([], 457, 0), ([], 17, 0)⟩,
  ⟨13999, ([97986001], 19, 1), ([], 17, 0), ([3617], 3, 1)⟩,
  ⟨14009, ([], 13, 0), ([], 617, 0), ([62671681, 3163], 7, 1)⟩,
  ⟨14011, ([], 137, 0), ([], 449, 0), ([], 17, 0)⟩,
  ⟨14029, ([], 17, 0), ([19367647191245641, 100192429], 5, 1), ([], 1601, 0)⟩,
  ⟨14033, ([], 5, 1), ([], 17, 0), ([94542449], 3, 1)⟩,
  ⟨14051, ([98715301], 7, 1), ([], 17, 2), ([], 433, 0)⟩,
  ⟨14057, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨14071, ([], 13, 0), ([], 257, 0), ([], 17, 0)⟩,
  ⟨14081, ([3733], 1867, 0), ([], 113, 0), ([], 17, 0)⟩,
  ⟨14083, ([], 5, 1), ([6217, 3109], 5, 1), ([], 17, 0)⟩,
  ⟨14087, ([], 5, 1), ([19689925038728881], 7, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered13900 : Covered censusCheck 13900 14100 :=
  packedSound censusCheck 13900 200 1434203884367471097403445156636978629553973234781610048116414366591692267122630453078315550771181838973062080865107469110236262146987524214554606670929894815
    rows13900 (by decide +kernel)

private def rows14100 : List Row := [
  ⟨14107, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨14143, ([], 5, 1), ([], 113, 0), ([], 241, 0)⟩,
  ⟨14149, ([], 13, 0), ([], 569, 0), ([], 17, 0)⟩,
  ⟨14153, ([], 5, 1), ([], 17, 0), ([], 193, 0)⟩,
  ⟨14159, ([100238641], 19, 1), ([], 17, 0), ([807663875173602276400185015533761], 7, 1)⟩,
  ⟨14173, ([], 5, 1), ([], 593, 0), ([], 17, 0)⟩,
  ⟨14177, ([], 5, 1), ([20197953209277121], 67, 0), ([815914627688295862931172329543041], 7, 1)⟩,
  ⟨14197, ([], 5, 1), ([], 17, 0), ([112129], 5, 1)⟩,
  ⟨14207, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨14221, ([12613], 7, 1), ([], 17, 0), ([112473043121], 3, 1)⟩,
  ⟨14243, ([], 5, 1), ([20576708324788201, 10288354162394101], 191, 0), ([], 17, 0)⟩,
  ⟨14249, ([101517001, 1637371], 11, 2), ([], 241, 0), ([], 17, 0)⟩,
  ⟨14251, ([], 29, 0), ([326893681], 127, 0), ([], 17, 0)⟩,
  ⟨14281, ([], 73, 0), ([20797181450567761, 2269], 5, 1), ([274986641], 3, 1)⟩,
  ⟨14293, ([], 5, 1), ([1025537], 3, 1), ([], 1249, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered14100 : Covered censusCheck 14100 14300 :=
  packedSound censusCheck 14100 200 3780470215756489461600557951819403517582527438053030879131357164338100184869661062594142624330808457126331084750554576937012924936632037474850342064192057504
    rows14100 (by decide +kernel)

private def rows14300 : List Row := [
  ⟨14303, ([], 5, 1), ([20925630814002241], 103, 0), ([], 17, 0)⟩,
  ⟨14321, ([], 13, 0), ([835001], 3, 1), ([], 17, 0)⟩,
  ⟨14323, ([], 5, 1), ([], 17, 0), ([365000929], 5, 1)⟩,
  ⟨14327, ([], 5, 1), ([21066435010829521, 10533217505414761], 23, 0), ([887589368131007559012227028519841], 7, 1)⟩,
  ⟨14341, ([], 41, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨14347, ([], 5, 1), ([], 41, 0), ([1169872046033], 3, 1)⟩,
  ⟨14369, ([], 17, 0), ([], 113, 0), ([204306913], 7, 1)⟩,
  ⟨14387, ([], 5, 1), ([16273], 79, 0), ([], 17, 0)⟩,
  ⟨14389, ([2633], 3, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨14401, ([], 29, 0), ([], 17, 0), ([18353], 19, 1)⟩,
  ⟨14407, ([], 5, 1), ([], 17, 0), ([22627217], 3, 1)⟩,
  ⟨14411, ([103838461], 7, 1), ([195049], 5, 1), ([], 17, 0)⟩,
  ⟨14419, ([103953781], 157, 0), ([], 1201, 0), ([], 17, 0)⟩,
  ⟨14423, ([], 5, 1), ([69481], 7, 1), ([], 17, 0)⟩,
  ⟨14431, ([], 97, 0), ([], 17, 0), ([342043969], 5, 1)⟩,
  ⟨14437, ([], 5, 1), ([], 433, 0), ([], 353, 0)⟩,
  ⟨14447, ([], 5, 1), ([1946641, 973321], 7, 1), ([], 17, 0)⟩,
  ⟨14449, ([], 113, 0), ([10503001], 769, 0), ([39313], 11, 0)⟩,
  ⟨14461, ([], 13, 0), ([21865696151655721], 19, 1), ([], 17, 0)⟩,
  ⟨14479, ([], 113, 2), ([89017], 47, 0), ([], 17, 0)⟩,
  ⟨14489, ([104965561], 13, 2), ([3137], 3, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered14300 : Covered censusCheck 14300 14500 :=
  packedSound censusCheck 14300 200 193386494521845947588448029038545741596905519750705506041975626387040537212434202132498425564044651708003548784187367119018948910058045835571836504128103707
    rows14300 (by decide +kernel)

private def rows14500 : List Row := [
  ⟨14503, ([], 5, 1), ([], 17, 0), ([8929], 19, 1)⟩,
  ⟨14519, ([105400681], 1231, 0), ([], 89, 0), ([37381537], 17, 0)⟩,
  ⟨14533, ([], 5, 1), ([], 17, 0), ([], 353, 0)⟩,
  ⟨14537, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨14543, ([], 5, 1), ([], 17, 0), ([43378758673], 211, 0)⟩,
  ⟨14549, ([], 229, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨14551, ([105865801], 7, 1), ([13929961], 113, 0), ([3365633], 3, 1)⟩,
  ⟨14557, ([], 5, 1), ([], 2017, 0), ([], 17, 0)⟩,
  ⟨14561, ([], 797, 0), ([], 17, 0), ([1249848737], 3, 1)⟩,
  ⟨14563, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨14591, ([], 13, 0), ([49755169], 5, 1), ([], 17, 0)⟩,
  ⟨14593, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨14621, ([], 37, 0), ([], 113, 0), ([80273], 3, 1)⟩,
  ⟨14627, ([], 5, 1), ([3512233], 11, 0), ([], 17, 0)⟩,
  ⟨14629, ([], 61, 0), ([], 17, 2), ([], 97, 0)⟩,
  ⟨14633, ([], 5, 1), ([], 89, 0), ([1466449], 5, 1)⟩,
  ⟨14639, ([], 109, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨14653, ([], 5, 1), ([], 257, 0), ([11515701809], 3, 1)⟩,
  ⟨14657, ([], 5, 1), ([23075459387433601], 631, 0), ([], 17, 0)⟩,
  ⟨14669, ([], 13, 0), ([], 17, 0), ([19457], 3, 1)⟩,
  ⟨14683, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨14699, ([10069], 19, 1), ([23341091652240601], 727, 0), ([], 17, 2)⟩
]

set_option maxRecDepth 4096 in
private theorem covered14500 : Covered censusCheck 14500 14700 :=
  packedSound censusCheck 14500 200 5099697028370676566430938797995220963539338462937195844349309609543436565580203962347229911341281433989967344301291565294329640346489841176489116668780010
    rows14500 (by decide +kernel)

private def rows14700 : List Row := [
  ⟨14713, ([], 5, 1), ([], 17, 0), ([26538929], 3, 1)⟩,
  ⟨14717, ([], 5, 1), ([], 337, 0), ([], 17, 0)⟩,
  ⟨14723, ([], 5, 1), ([8089], 5, 1), ([17649217], 257, 0)⟩,
  ⟨14731, ([2557], 1279, 0), ([], 17, 0), ([], 593, 0)⟩,
  ⟨14737, ([], 5, 1), ([], 17, 0), ([3706193], 3, 1)⟩,
  ⟨14741, ([], 277, 0), ([], 17, 0), ([14561], 3, 1)⟩,
  ⟨14747, ([], 5, 1), ([], 17, 0), ([], 769, 0)⟩,
  ⟨14753, ([], 5, 1), ([23685980859359041], 7, 1), ([], 17, 0)⟩,
  ⟨14759, ([], 137, 0), ([], 113, 2), ([], 17, 0)⟩,
  ⟨14767, ([], 5, 1), ([3427513], 293, 0), ([], 17, 0)⟩,
  ⟨14771, ([], 1109, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨14779, ([109209421], 7, 1), ([87641], 3, 1), ([], 17, 2)⟩,
  ⟨14783, ([], 5, 1), ([23879229634296961], 1423, 0), ([], 17, 0)⟩,
  ⟨14797, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨14813, ([], 5, 1), ([116258633], 3, 1), ([], 17, 0)⟩,
  ⟨14821, ([4993], 11, 0), ([], 113, 0), ([], 17, 0)⟩,
  ⟨14827, ([], 5, 1), ([24164797191362521], 151, 0), ([], 17, 0)⟩,
  ⟨14831, ([], 29, 0), ([], 457, 0), ([], 17, 0)⟩,
  ⟨14843, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨14851, ([], 13, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨14867, ([], 5, 1), ([], 17, 0), ([], 401, 0)⟩,
  ⟨14869, ([110543581, 1782961, 891481, 445741], 11, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨14879, ([], 17, 0), ([24505579635349441], 19, 1), ([155339809], 5, 1)⟩,
  ⟨14887, ([], 5, 1), ([2358617], 3, 1), ([], 17, 0)⟩,
  ⟨14891, ([110870941], 7, 1), ([], 97, 0), ([], 1217, 0)⟩,
  ⟨14897, ([], 5, 1), ([], 41, 0), ([], 17, 2)⟩
]

set_option maxRecDepth 4096 in
private theorem covered14700 : Covered censusCheck 14700 14900 :=
  packedSound censusCheck 14700 200 2501097162786060214470371245548798286982574398969851489327784567070709813990576689498822086655284284728378791922882425223127969157577416441296391101473754871
    rows14700 (by decide +kernel)

private def rows14900 : List Row := [
  ⟨14923, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨14929, ([], 13, 0), ([24836641950375841], 283, 0), ([], 17, 0)⟩,
  ⟨14939, ([], 17, 0), ([], 337, 0), ([430682913889], 5, 1)⟩,
  ⟨14947, ([], 5, 1), ([], 617, 0), ([], 593, 0)⟩,
  ⟨14951, ([8573], 3, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨14957, ([], 5, 1), ([62634049], 5, 1), ([], 17, 0)⟩,
  ⟨14969, ([], 53, 0), ([], 17, 0), ([29383143420833], 3, 1)⟩,
  ⟨14983, ([], 5, 1), ([25197944927651761], 7, 1), ([], 17, 0)⟩,
  ⟨15013, ([], 5, 1), ([], 17, 0), ([110753], 3, 1)⟩,
  ⟨15017, ([], 5, 1), ([], 1657, 0), ([], 17, 0)⟩,
  ⟨15031, ([112965481], 7, 1), ([25522399569191761], 19, 1), ([], 17, 0)⟩,
  ⟨15053, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨15061, ([113416861], 13, 0), ([], 41, 0), ([2753], 3, 1)⟩,
  ⟨15073, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨15077, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨15083, ([], 5, 1), ([23761], 109, 2), ([], 1601, 0)⟩,
  ⟨15091, ([113869141, 56934571, 14233643], 3, 1), ([], 41, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered14900 : Covered censusCheck 14900 15100 :=
  packedSound censusCheck 14900 200 227181441586077053737271175233992735460077729714610183079658289767771082187110866121596089194685199352430553924184409297632206592630728607852078038195196754
    rows14900 (by decide +kernel)

private def rows15100 : List Row := [
  ⟨15101, ([], 13, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨15107, ([], 5, 1), ([12577], 19, 1), ([], 17, 0)⟩,
  ⟨15121, ([], 29, 0), ([], 17, 0), ([4721], 3, 1)⟩,
  ⟨15131, ([], 173, 0), ([78737], 3, 1), ([], 257, 0)⟩,
  ⟨15137, ([], 5, 1), ([15497], 3, 1), ([], 17, 0)⟩,
  ⟨15139, ([], 37, 0), ([], 17, 0), ([], 241, 0)⟩,
  ⟨15149, ([], 397, 0), ([], 17, 0), ([244730736449], 3, 1)⟩,
  ⟨15161, ([], 41, 0), ([12713], 3, 1), ([], 17, 0)⟩,
  ⟨15173, ([], 5, 1), ([], 17, 0), ([], 577, 0)⟩,
  ⟨15187, ([], 5, 1), ([26598550862505481], 7, 1), ([], 17, 0)⟩,
  ⟨15193, ([], 5, 1), ([], 401, 0), ([], 17, 0)⟩,
  ⟨15199, ([], 449, 0), ([], 409, 0), ([522193388113], 379, 0)⟩,
  ⟨15217, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨15227, ([], 5, 1), ([], 257, 0), ([], 17, 0)⟩,
  ⟨15233, ([], 5, 1), ([26922276028757761], 1951, 0), ([6961], 59, 2)⟩,
  ⟨15241, ([], 13, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨15259, ([], 761, 0), ([165601, 2671], 167, 0), ([], 17, 0)⟩,
  ⟨15263, ([], 5, 1), ([], 281, 0), ([], 17, 0)⟩,
  ⟨15269, ([116571181], 7, 1), ([27177680246327161, 13588840123163581, 8527], 13, 0), ([], 17, 0)⟩,
  ⟨15271, ([], 29, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨15277, ([], 5, 1), ([843172529], 3, 1), ([], 17, 2)⟩,
  ⟨15287, ([], 5, 1), ([], 569, 0), ([1491242007241786976953098053964961], 373, 0)⟩,
  ⟨15289, ([], 233, 0), ([27320354289948721, 41047], 7, 1), ([], 17, 0)⟩,
  ⟨15299, ([2693], 3, 1), ([], 113, 0), ([], 97, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered15100 : Covered censusCheck 15100 15300 :=
  packedSound censusCheck 15100 200 5131408284438887560418856074997354491150940632883698866070961593457792633097138742007065023643373587668648639307223524464796178723242612947750871831273136
    rows15100 (by decide +kernel)

private def rows15300 : List Row := [
  ⟨15307, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨15313, ([], 5, 1), ([3833], 3, 1), ([], 241, 0)⟩,
  ⟨15319, ([], 13, 0), ([], 17, 0), ([26742977], 3, 1)⟩,
  ⟨15329, ([], 29, 0), ([52937], 3, 1), ([], 17, 0)⟩,
  ⟨15331, ([117519781, 2287], 11, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨15349, ([], 37, 0), ([], 17, 0), ([427457], 3, 1)⟩,
  ⟨15359, ([], 193, 0), ([], 17, 0), ([4337], 3, 1)⟩,
  ⟨15361, ([], 13, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨15373, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨15377, ([], 5, 1), ([], 17, 0), ([4481], 3, 1)⟩,
  ⟨15383, ([], 5, 1), ([], 17, 0), ([10273], 11, 0)⟩,
  ⟨15391, ([], 149, 0), ([], 337, 0), ([], 17, 0)⟩,
  ⟨15401, ([], 97, 0), ([252881], 3, 1), ([1582564324343001868063282712301601, 300667, 75167], 3, 1)⟩,
  ⟨15413, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨15427, ([], 5, 1), ([], 17, 2), ([21121], 59, 0)⟩,
  ⟨15439, ([], 13, 0), ([], 569, 0), ([], 17, 0)⟩,
  ⟨15443, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨15451, ([2293], 37, 0), ([], 17, 2), ([2458189200641], 3, 1)⟩,
  ⟨15461, ([119521261], 7, 1), ([], 17, 0), ([8641], 29, 0)⟩,
  ⟨15467, ([], 5, 1), ([989873], 3, 1), ([], 17, 0)⟩,
  ⟨15473, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨15493, ([], 5, 1), ([28807932306118201], 2053, 0), ([], 17, 0)⟩,
  ⟨15497, ([], 5, 1), ([28837694485913041, 110080303], 17, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered15300 : Covered censusCheck 15300 15500 :=
  packedSound censusCheck 15300 200 714677568248213342600566479840336510480442130531456585239559472208153575943867558378628130303436209385858260930437819233119480402464377931505489220644404758
    rows15300 (by decide +kernel)

private def rows15500 : List Row := [
  ⟨15511, ([], 109, 0), ([], 409, 0), ([], 17, 0)⟩,
  ⟨15527, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨15541, ([], 89, 0), ([], 401, 0), ([], 17, 2)⟩,
  ⟨15551, ([], 17, 0), ([251609], 3, 1), ([7841], 3, 1)⟩,
  ⟨15559, ([], 17, 0), ([], 73, 0), ([], 113, 0)⟩,
  ⟨15569, ([], 13, 0), ([3457], 19, 1), ([], 17, 0)⟩,
  ⟨15581, ([], 137, 0), ([], 17, 0), ([], 353, 0)⟩,
  ⟨15583, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨15601, ([], 149, 0), ([29619638362111201], 19, 1), ([], 17, 0)⟩,
  ⟨15607, ([], 5, 1), ([], 41, 0), ([1760051790393357774251646176925601], 61, 0)⟩,
  ⟨15619, ([], 17, 0), ([], 593, 0), ([32042753], 3, 1)⟩,
  ⟨15629, ([3137], 3, 1), ([2521817], 3, 1), ([], 17, 0)⟩,
  ⟨15641, ([2833], 13, 0), ([29924580328228081], 7, 1), ([2129], 3, 1)⟩,
  ⟨15643, ([], 5, 1), ([18610913], 3, 1), ([], 17, 0)⟩,
  ⟨15647, ([], 5, 1), ([], 281, 0), ([], 17, 0)⟩,
  ⟨15649, ([], 73, 0), ([], 17, 0), ([44017], 13, 0)⟩,
  ⟨15661, ([], 17, 0), ([30077931268410121], 379, 0), ([1071121], 13, 2)⟩,
  ⟨15667, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨15671, ([], 41, 0), ([1196281, 598141], 37, 0), ([], 17, 2)⟩,
  ⟨15679, ([], 229, 0), ([30216450359571841], 523, 0), ([], 17, 0)⟩,
  ⟨15683, ([], 5, 1), ([], 17, 0), ([], 193, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered15500 : Covered censusCheck 15500 15700 :=
  packedSound censusCheck 15500 200 198213774049051191798873442955787612168127584645355058559606931327851253139791241426156471724495860320573983546524955733139552607035481982292735465171377277
    rows15500 (by decide +kernel)

private def rows15700 : List Row := [
  ⟨15727, ([], 5, 1), ([], 17, 0), ([132313217], 3, 1)⟩,
  ⟨15731, ([], 37, 0), ([], 577, 0), ([], 17, 0)⟩,
  ⟨15733, ([], 5, 1), ([], 17, 0), ([1876991671686065746557582998604721, 43426681], 13, 0)⟩,
  ⟨15737, ([], 5, 1), ([], 401, 0), ([], 17, 2)⟩,
  ⟨15739, ([123858061, 61929031], 11, 0), ([4129], 5, 1), ([], 17, 0)⟩,
  ⟨15749, ([], 61, 0), ([2129], 3, 1), ([], 17, 0)⟩,
  ⟨15761, ([], 13, 0), ([], 17, 2), ([72370769], 3, 1)⟩,
  ⟨15767, ([], 5, 1), ([], 17, 0), ([401906497], 7, 1)⟩,
  ⟨15773, ([], 5, 1), ([30947617292962921], 103, 0), ([], 17, 0)⟩,
  ⟨15787, ([], 5, 1), ([31057639186069081], 19, 1), ([], 17, 0)⟩,
  ⟨15791, ([], 997, 0), ([], 17, 0), ([], 241, 0)⟩,
  ⟨15797, ([], 5, 1), ([455953, 227977, 113989], 5, 1), ([3329], 3, 1)⟩,
  ⟨15803, ([], 5, 1), ([33641], 3, 1), ([], 17, 0)⟩,
  ⟨15809, ([2969], 3, 1), ([57193, 28597], 79, 0), ([], 337, 0)⟩,
  ⟨15817, ([], 5, 1), ([], 193, 0), ([], 17, 0)⟩,
  ⟨15823, ([], 5, 1), ([], 41, 0), ([], 97, 0)⟩,
  ⟨15859, ([26237], 3, 1), ([], 17, 0), ([4899329], 3, 1)⟩,
  ⟨15877, ([], 5, 1), ([31771943638699321], 37, 0), ([2018912805161372436132570014323441, 5379395216023, 672424402003], 53, 0)⟩,
  ⟨15881, ([], 13, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨15887, ([], 5, 1), ([], 17, 0), ([9857], 3, 1)⟩,
  ⟨15889, ([6581], 3, 1), ([], 113, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered15700 : Covered censusCheck 15700 15900 :=
  packedSound censusCheck 15700 200 898300791966274582669834375044050265268606603830307536770103784121268774120778809965007342767083431457662643255584190179909457407767911632697631956987628925
    rows15700 (by decide +kernel)

private def rows15900 : List Row := [
  ⟨15901, ([126420901, 63210451], 1129, 0), ([16097], 3, 1), ([], 17, 0)⟩,
  ⟨15907, ([], 5, 1), ([124769], 3, 1), ([], 17, 0)⟩,
  ⟨15913, ([], 5, 1), ([4057], 2029, 0), ([1079128986241], 1471, 0)⟩,
  ⟨15919, ([3697], 43, 2), ([], 89, 0), ([], 17, 0)⟩,
  ⟨15923, ([], 5, 1), ([754073], 3, 1), ([], 17, 0)⟩,
  ⟨15937, ([], 5, 1), ([], 17, 0), ([65761], 131, 0)⟩,
  ⟨15959, ([], 13, 0), ([32433416803940881], 577, 0), ([2103853051156309359293030678230561], 37, 0)⟩,
  ⟨15971, ([], 61, 0), ([], 17, 0), ([], 1201, 0)⟩,
  ⟨15973, ([], 5, 1), ([11113, 5557], 7, 1), ([], 17, 0)⟩,
  ⟨15991, ([], 29, 0), ([32694334184675281], 7, 1), ([], 17, 0)⟩,
  ⟨16001, ([], 17, 0), ([], 353, 0), ([116833, 58417, 29209], 5, 1)⟩,
  ⟨16007, ([], 5, 1), ([32825381642977201], 673, 0), ([], 17, 0)⟩,
  ⟨16033, ([], 5, 1), ([], 17, 0), ([2183173971466767080261868450837121], 37, 0)⟩,
  ⟨16057, ([], 5, 1), ([], 17, 0), ([167953], 79, 0)⟩,
  ⟨16061, ([], 17, 0), ([33270576998314921], 7, 1), ([555041], 3, 1)⟩,
  ⟨16063, ([], 5, 1), ([], 17, 0), ([], 257, 0)⟩,
  ⟨16067, ([], 5, 1), ([], 17, 0), ([95633], 3, 1)⟩,
  ⟨16069, ([], 17, 0), ([], 41, 0), ([], 193, 0)⟩,
  ⟨16073, ([], 5, 1), ([], 17, 0), ([], 1889, 0)⟩,
  ⟨16087, ([], 5, 1), ([], 1321, 0), ([], 17, 0)⟩,
  ⟨16091, ([129460141], 7, 1), ([], 17, 0), ([], 577, 0)⟩,
  ⟨16097, ([], 5, 1), ([], 17, 0), ([4500075409], 5, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered15900 : Covered censusCheck 15900 16100 :=
  packedSound censusCheck 15900 200 1071961258064224301962001074678730164852752357054447172962717265414389843813910183331629557343130675858321605158361398155734942879977179100701452294912519886
    rows15900 (by decide +kernel)

private def rows16100 : List Row := [
  ⟨16103, ([], 5, 1), ([6089], 3, 1), ([], 241, 0)⟩,
  ⟨16111, ([9157], 19, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨16127, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨16139, ([130233661], 13, 0), ([], 241, 0), ([], 17, 0)⟩,
  ⟨16141, ([], 13, 0), ([], 17, 0), ([7121], 3, 1)⟩,
  ⟨16183, ([], 5, 1), ([2593], 1297, 0), ([], 257, 0)⟩,
  ⟨16187, ([], 5, 1), ([], 257, 0), ([], 17, 0)⟩,
  ⟨16189, ([7457], 3, 1), ([], 769, 0), ([], 17, 0)⟩,
  ⟨16193, ([], 5, 1), ([], 17, 0), ([], 257, 0)⟩,
  ⟨16217, ([], 5, 1), ([], 1153, 0), ([], 97, 0)⟩,
  ⟨16223, ([], 5, 1), ([], 1321, 0), ([], 17, 0)⟩,
  ⟨16229, ([], 13, 0), ([1961929], 5, 1), ([], 17, 0)⟩,
  ⟨16231, ([], 17, 0), ([119489113, 59744557, 29872279], 5, 1), ([715681], 11, 0)⟩,
  ⟨16249, ([], 37, 0), ([], 97, 2), ([], 17, 2)⟩,
  ⟨16253, ([], 5, 1), ([34890255177440041, 41203, 10301], 3, 1), ([488991857], 3, 1)⟩,
  ⟨16267, ([], 5, 1), ([], 17, 0), ([], 1601, 0)⟩,
  ⟨16273, ([], 5, 1), ([3121], 7, 1), ([], 241, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered16100 : Covered censusCheck 16100 16300 :=
  packedSound censusCheck 16100 200 241665833079754848516556863370799743868450105235869266677901394541362500738055477252648740749178797623452472255541563233848160148684148795201681643430836155
    rows16100 (by decide +kernel)

private def rows16300 : List Row := [
  ⟨16301, ([], 53, 0), ([], 17, 0), ([], 1217, 0)⟩,
  ⟨16319, ([7177], 37, 0), ([106297, 53149], 5, 1), ([], 257, 0)⟩,
  ⟨16333, ([], 5, 1), ([2473], 1237, 0), ([2532198229885568618928934744949521], 7, 1)⟩,
  ⟨16339, ([], 29, 0), ([], 17, 2), ([573473], 3, 1)⟩,
  ⟨16349, ([], 13, 0), ([12497], 3, 1), ([], 17, 0)⟩,
  ⟨16361, ([133841161], 7, 1), ([23537], 3, 1), ([], 17, 0)⟩,
  ⟨16363, ([], 5, 1), ([], 17, 2), ([16673], 3, 1)⟩,
  ⟨16369, ([2617], 7, 1), ([], 17, 0), ([8136433], 23, 0)⟩,
  ⟨16381, ([], 229, 0), ([38737273, 19368637], 19, 1), ([], 17, 0)⟩,
  ⟨16411, ([], 13, 0), ([], 1553, 0), ([], 17, 0)⟩,
  ⟨16417, ([], 5, 1), ([36319946245508161, 18159973122754081, 56921], 3, 1), ([], 17, 0)⟩,
  ⟨16421, ([], 401, 0), ([36355356585938041, 18177678292969021, 86269], 5, 1), ([67073], 3, 1)⟩,
  ⟨16427, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨16433, ([], 5, 1), ([24697], 53, 0), ([], 17, 2)⟩,
  ⟨16447, ([], 5, 1), ([], 17, 0), ([26961096401], 3, 1)⟩,
  ⟨16451, ([4253], 3, 1), ([133417], 19, 1), ([], 17, 0)⟩,
  ⟨16453, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨16477, ([], 5, 1), ([], 89, 0), ([41969], 3, 1)⟩,
  ⟨16481, ([], 61, 0), ([], 17, 0), ([2129], 3, 1)⟩,
  ⟨16487, ([], 5, 1), ([36943373958263281], 1063, 0), ([], 17, 0)⟩,
  ⟨16493, ([], 5, 1), ([1146994817], 3, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered16300 : Covered censusCheck 16300 16500 :=
  packedSound censusCheck 16300 200 540999192712918940367007358117619055019277777711862580499580813019093170999290041534385155505304565702659839172809094006101773780529056788519927166485876359
    rows16300 (by decide +kernel)

private def rows16500 : List Row := [
  ⟨16519, ([136438681, 68219341], 37, 0), ([], 281, 0), ([], 17, 0)⟩,
  ⟨16529, ([3209], 3, 1), ([37321262191940641, 6040663], 7, 1), ([], 17, 0)⟩,
  ⟨16547, ([], 5, 1), ([], 577, 0), ([], 17, 0)⟩,
  ⟨16553, ([], 5, 1), ([14689561], 41, 0), ([], 17, 0)⟩,
  ⟨16561, ([], 457, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨16567, ([], 5, 1), ([], 17, 0), ([1769777], 3, 1)⟩,
  ⟨16573, ([], 5, 1), ([], 17, 0), ([126600986513], 3, 1)⟩,
  ⟨16603, ([], 5, 1), ([37994110017016441, 18997055008508221, 2339], 3, 1), ([], 17, 0)⟩,
  ⟨16607, ([], 5, 1), ([], 17, 2), ([], 769, 0)⟩,
  ⟨16619, ([], 13, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨16631, ([], 661, 0), ([], 89, 0), ([], 17, 2)⟩,
  ⟨16633, ([], 5, 1), ([38269461784221361], 61, 0), ([], 17, 0)⟩,
  ⟨16649, ([5653], 11, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨16651, ([2293], 37, 0), ([], 17, 0), ([], 113, 0)⟩,
  ⟨16657, ([], 5, 1), ([57041], 3, 1), ([], 17, 0)⟩,
  ⟨16661, ([], 13, 2), ([], 353, 0), ([], 977, 0)⟩,
  ⟨16673, ([], 5, 1), ([], 41, 0), ([], 241, 0)⟩,
  ⟨16691, ([139294741], 67, 0), ([38806049461924681], 7, 1), ([], 17, 0)⟩,
  ⟨16693, ([], 5, 1), ([2393], 3, 1), ([22273], 7, 1)⟩,
  ⟨16699, ([4673], 3, 1), ([38880501960636601], 19, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered16500 : Covered censusCheck 16500 16700 :=
  packedSound censusCheck 16500 200 77378791725890613751768844565748686548607017897391893657767486236629030816954708420552763373288755089987199780268750155350846286956766737510621502031127471
    rows16500 (by decide +kernel)

private def rows16700 : List Row := [
  ⟨16703, ([], 5, 1), ([], 17, 0), ([], 257, 0)⟩,
  ⟨16729, ([139929721, 2256931, 564233], 3, 1), ([22361593], 19, 1), ([37105489], 5, 1)⟩,
  ⟨16741, ([], 17, 0), ([29569], 5, 1), ([], 193, 0)⟩,
  ⟨16747, ([], 5, 1), ([], 17, 0), ([1161247873], 23, 0)⟩,
  ⟨16759, ([], 97, 0), ([], 1033, 0), ([], 17, 0)⟩,
  ⟨16763, ([], 5, 1), ([11393], 3, 1), ([], 97, 0)⟩,
  ⟨16787, ([], 5, 1), ([], 17, 0), ([14557393], 1103, 0)⟩,
  ⟨16811, ([], 421, 0), ([], 17, 0), ([3189469030746899785725587414030641], 271, 0)⟩,
  ⟨16823, ([], 5, 1), ([25073], 3, 1), ([], 17, 0)⟩,
  ⟨16829, ([], 37, 0), ([1524377], 3, 1), ([3185104894033], 19, 1)⟩,
  ⟨16831, ([], 53, 0), ([], 97, 0), ([14877857], 3, 1)⟩,
  ⟨16843, ([], 5, 1), ([31454201], 3, 1), ([3238363482558893911783619391169201, 3259], 5, 1)⟩,
  ⟨16871, ([142315321, 71157661], 967, 0), ([40507300898035441, 38833, 19417], 19, 1), ([], 17, 0)⟩,
  ⟨16879, ([], 13, 0), ([], 17, 0), ([], 113, 0)⟩,
  ⟨16883, ([], 5, 1), ([], 17, 0), ([3300402961140159332075886478843921], 283, 0)⟩,
  ⟨16889, ([], 373, 0), ([], 17, 0), ([11795681], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered16700 : Covered censusCheck 16700 16900 :=
  packedSound censusCheck 16700 200 260977805503322364046936813643454967329145407669585842226753217200372399655777468602935398135484419811352302004701348084044551400730167326524221153590600739
    rows16700 (by decide +kernel)

private def rows16900 : List Row := [
  ⟨16901, ([], 41, 0), ([40796190524863801], 7, 1), ([], 17, 0)⟩,
  ⟨16903, ([], 5, 1), ([9241, 4621, 2311], 17, 2), ([], 17, 0)⟩,
  ⟨16921, ([], 13, 0), ([40989640203149041], 61, 0), ([], 17, 0)⟩,
  ⟨16927, ([], 5, 1), ([2271337], 29, 0), ([], 17, 0)⟩,
  ⟨16931, ([], 13, 0), ([113765329], 5, 1), ([], 929, 0)⟩,
  ⟨16937, ([], 5, 1), ([28121017, 14060509], 5, 1), ([], 17, 0)⟩,
  ⟨16943, ([], 5, 1), ([4409], 3, 1), ([], 17, 0)⟩,
  ⟨16963, ([], 5, 1), ([85838201], 3, 1), ([], 17, 0)⟩,
  ⟨16979, ([], 17, 0), ([2902609], 5, 1), ([2424659441], 3, 1)⟩,
  ⟨16981, ([144177181], 157, 0), ([], 17, 0), ([], 193, 0)⟩,
  ⟨16987, ([], 5, 1), ([], 73, 0), ([], 97, 0)⟩,
  ⟨16993, ([], 5, 1), ([], 193, 0), ([], 17, 0)⟩,
  ⟨17011, ([], 29, 0), ([], 89, 0), ([], 17, 2)⟩,
  ⟨17021, ([], 17, 0), ([], 233, 0), ([], 113, 0)⟩,
  ⟨17027, ([], 5, 1), ([], 193, 0), ([], 17, 0)⟩,
  ⟨17029, ([], 269, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨17033, ([], 5, 1), ([], 809, 0), ([3542412858896316875815811900745121], 7, 1)⟩,
  ⟨17041, ([145197841], 37, 0), ([], 1753, 0), ([], 17, 0)⟩,
  ⟨17047, ([], 5, 1), ([42224240735421841, 21112120367710921], 11, 0), ([4673], 19, 1)⟩,
  ⟨17053, ([], 5, 1), ([], 17, 0), ([11057], 19, 1)⟩,
  ⟨17077, ([], 5, 1), ([], 17, 0), ([25153, 12577], 19, 1)⟩,
  ⟨17093, ([], 5, 1), ([], 17, 0), ([83537], 3, 1)⟩,
  ⟨17099, ([11777], 3, 1), ([141407689], 19, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered16900 : Covered censusCheck 16900 17100 :=
  packedSound censusCheck 16900 200 5089108995042443829275603068209437428834288707549931958045528342455116083230886788790143566325709221678526704024002546561044453558880553805880793575814591
    rows16900 (by decide +kernel)

private def rows17100 : List Row := [
  ⟨17107, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨17117, ([], 5, 1), ([], 17, 0), ([6191194241], 3, 1)⟩,
  ⟨17123, ([], 5, 1), ([30977], 3, 1), ([3694952483152949230418967394927441], 1993, 0)⟩,
  ⟨17137, ([], 5, 1), ([], 617, 0), ([], 433, 0)⟩,
  ⟨17159, ([147215641], 7, 1), ([], 457, 0), ([], 17, 0)⟩,
  ⟨17167, ([], 5, 1), ([434561], 3, 1), ([], 17, 0)⟩,
  ⟨17183, ([], 5, 1), ([43587901892314561], 1069, 0), ([], 977, 0)⟩,
  ⟨17189, ([], 109, 0), ([], 17, 0), ([3810437977521229944823528133174641], 19, 1)⟩,
  ⟨17191, ([], 13, 0), ([1022209], 5, 1), ([5361361, 2680681], 353, 0)⟩,
  ⟨17203, ([], 5, 1), ([], 1601, 0), ([31044056330849], 3, 1)⟩,
  ⟨17207, ([], 5, 1), ([43831934572280401], 571, 0), ([], 17, 0)⟩,
  ⟨17209, ([], 29, 0), ([], 409, 0), ([], 17, 2)⟩,
  ⟨17231, ([], 389, 0), ([44076990507992161], 19, 1), ([], 17, 0)⟩,
  ⟨17239, ([], 733, 0), ([44158903703650321], 61, 0), ([], 97, 0)⟩,
  ⟨17257, ([], 5, 1), ([], 17, 0), ([20738626694561], 3, 1)⟩,
  ⟨17291, ([149489341, 74744671], 179, 0), ([], 17, 0), ([], 449, 0)⟩,
  ⟨17293, ([], 5, 1), ([4129], 5, 1), ([], 97, 0)⟩,
  ⟨17299, ([], 137, 0), ([], 41, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered17100 : Covered censusCheck 17100 17300 :=
  packedSound censusCheck 17100 200 14614547291134290103719349209868240236005670423961732972479113733687261332070857258670194329521987428349107960015850449003575374187197289432939873701053146
    rows17100 (by decide +kernel)

private def rows17300 : List Row := [
  ⟨17317, ([], 5, 1), ([6689], 3, 1), ([], 17, 0)⟩,
  ⟨17321, ([], 13, 0), ([], 17, 0), ([6449], 3, 1)⟩,
  ⟨17327, ([], 5, 1), ([], 193, 0), ([14177], 3, 1)⟩,
  ⟨17333, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨17341, ([], 97, 0), ([], 401, 0), ([1464817], 73, 0)⟩,
  ⟨17351, ([], 1741, 0), ([6610249], 5, 1), ([], 17, 0)⟩,
  ⟨17359, ([], 29, 0), ([], 17, 0), ([290993], 3, 1)⟩,
  ⟨17377, ([], 5, 1), ([144569], 3, 1), ([], 17, 0)⟩,
  ⟨17383, ([], 5, 1), ([], 17, 0), ([4168385204176805880672413478397921], 7, 1)⟩,
  ⟨17387, ([], 5, 1), ([], 41, 0), ([886331569], 19, 1)⟩,
  ⟨17389, ([], 13, 0), ([], 17, 0), ([11393], 3, 1)⟩,
  ⟨17393, ([], 5, 1), ([], 17, 0), ([35201], 3, 1)⟩,
  ⟨17401, ([], 73, 0), ([], 881, 0), ([], 17, 0)⟩,
  ⟨17417, ([], 5, 1), ([], 17, 0), ([4001], 3, 1)⟩,
  ⟨17419, ([151710781], 19, 1), ([], 449, 0), ([], 17, 0)⟩,
  ⟨17431, ([4093], 23, 0), ([583273], 59, 0), ([], 17, 0)⟩,
  ⟨17443, ([], 5, 1), ([], 881, 0), ([173054753], 3, 1)⟩,
  ⟨17449, ([152233801], 7, 1), ([25766017], 283, 0), ([], 17, 0)⟩,
  ⟨17467, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨17471, ([11941], 7, 1), ([], 113, 0), ([], 17, 2)⟩,
  ⟨17477, ([], 5, 1), ([295601], 3, 1), ([5569], 5, 1)⟩,
  ⟨17483, ([], 5, 1), ([46712577846836761], 7, 1), ([], 17, 0)⟩,
  ⟨17489, ([], 17, 0), ([115155241, 3323], 3, 1), ([100769], 3, 1)⟩,
  ⟨17491, ([14821, 7411], 17, 0), ([], 17, 0), ([34292348561], 3, 1)⟩,
  ⟨17497, ([], 5, 1), ([], 113, 0), ([], 401, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered17300 : Covered censusCheck 17300 17500 :=
  packedSound censusCheck 17300 200 178901198818636609311548331811875733126356916084871477363961050192761581867174066511205154222265147960949969384105050313234537340817915515475797910403192294
    rows17300 (by decide +kernel)

private def rows17500 : List Row := [
  ⟨17509, ([153282541], 7, 1), ([14593, 7297], 41, 0), ([25633], 7, 1)⟩,
  ⟨17519, ([], 13, 0), ([], 17, 2), ([239521], 23, 0)⟩,
  ⟨17539, ([], 41, 0), ([47313961996071721], 19, 1), ([], 17, 0)⟩,
  ⟨17551, ([4729], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨17569, ([], 37, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨17573, ([], 5, 1), ([], 457, 0), ([], 17, 0)⟩,
  ⟨17579, ([], 61, 0), ([], 1361, 0), ([4559564182910476656614854723583281], 7, 1)⟩,
  ⟨17581, ([], 13, 0), ([47768796540708361], 7, 1), ([], 17, 0)⟩,
  ⟨17597, ([], 5, 1), ([], 17, 0), ([4597048404028675666578013352598481], 67, 0)⟩,
  ⟨17599, ([], 17, 0), ([], 401, 0), ([6353], 3, 1)⟩,
  ⟨17609, ([155038441], 19, 1), ([], 337, 0), ([], 17, 0)⟩,
  ⟨17623, ([], 5, 1), ([], 241, 0), ([], 17, 0)⟩,
  ⟨17627, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨17657, ([], 5, 1), ([], 41, 2), ([], 17, 0)⟩,
  ⟨17659, ([], 13, 0), ([], 89, 0), ([], 673, 0)⟩,
  ⟨17669, ([156096781], 1579, 0), ([], 257, 0), ([], 17, 2)⟩,
  ⟨17681, ([2689], 5, 1), ([48864932246326561, 24432466123163281], 191, 0), ([], 97, 0)⟩,
  ⟨17683, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered17500 : Covered censusCheck 17500 17700 :=
  packedSound censusCheck 17500 200 719653522147807395269292073111726446690765746053910649554771751873422599387087526753854184683195283048937354957106072377853792778201169907783630004471449380
    rows17500 (by decide +kernel)

private def rows17700 : List Row := [
  ⟨17707, ([], 5, 1), ([49152991377773401], 7, 1), ([], 17, 0)⟩,
  ⟨17713, ([], 5, 1), ([], 193, 0), ([54833], 19, 1)⟩,
  ⟨17729, ([], 37, 0), ([], 17, 0), ([], 193, 0)⟩,
  ⟨17737, ([], 5, 1), ([], 257, 0), ([], 17, 0)⟩,
  ⟨17747, ([], 5, 1), ([], 193, 0), ([4241], 3, 1)⟩,
  ⟨17749, ([], 257, 0), ([], 73, 0), ([89681], 3, 1)⟩,
  ⟨17761, ([], 17, 0), ([], 73, 0), ([199396038533921], 3, 1)⟩,
  ⟨17783, ([], 5, 1), ([50002315757418961], 7, 1), ([], 113, 0)⟩,
  ⟨17789, ([], 13, 0), ([], 937, 0), ([], 17, 0)⟩,
  ⟨17791, ([], 37, 0), ([], 17, 0), ([], 401, 0)⟩,
  ⟨17807, ([], 5, 1), ([], 17, 0), ([], 1697, 0)⟩,
  ⟨17827, ([], 5, 1), ([50499033038060521, 12716887], 41, 0), ([], 17, 0)⟩,
  ⟨17837, ([], 5, 1), ([], 89, 0), ([25505829270241], 1571, 0)⟩,
  ⟨17839, ([], 73, 0), ([], 881, 0), ([], 17, 0)⟩,
  ⟨17851, ([159329101, 79664551], 11, 0), ([], 137, 0), ([11953], 43, 0)⟩,
  ⟨17863, ([], 5, 1), ([], 73, 0), ([1744273], 7, 1)⟩,
  ⟨17881, ([], 29, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨17891, ([], 53, 0), ([202913033], 3, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered17700 : Covered censusCheck 17700 17900 :=
  packedSound censusCheck 17700 200 555384400051115656851961511680645471727606535970932154418335299077863354343941004637585368543622972024442157092589384945220167110372213442210921766481510264
    rows17700 (by decide +kernel)

private def rows17900 : List Row := [
  ⟨17903, ([], 5, 1), ([], 17, 0), ([], 353, 0)⟩,
  ⟨17909, ([], 13, 0), ([], 17, 0), ([12167569], 5, 1)⟩,
  ⟨17911, ([], 577, 0), ([51457577864487121], 43, 0), ([], 17, 0)⟩,
  ⟨17921, ([160581121], 19, 1), ([], 1601, 0), ([], 17, 0)⟩,
  ⟨17923, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨17929, ([], 1913, 0), ([], 233, 0), ([], 17, 0)⟩,
  ⟨17939, ([], 17, 0), ([337121], 3, 1), ([172657], 131, 0)⟩,
  ⟨17957, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨17959, ([161262841], 19, 1), ([], 1033, 0), ([], 17, 0)⟩,
  ⟨17971, ([], 13, 0), ([], 17, 0), ([41953], 11, 0)⟩,
  ⟨17977, ([], 5, 1), ([], 17, 0), ([5453907296883606282739156227308641], 853, 0)⟩,
  ⟨17981, ([161658181], 7, 1), ([208211777], 3, 1), ([], 17, 0)⟩,
  ⟨17987, ([], 5, 1), ([74929], 5, 1), ([5478225203124195986988160138641361], 19, 1)⟩,
  ⟨17989, ([161802061], 19, 1), ([81457], 13, 2), ([], 17, 0)⟩,
  ⟨18013, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨18041, ([], 17, 0), ([], 73, 0), ([1359937, 679969], 5, 1)⟩,
  ⟨18043, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨18047, ([], 5, 1), ([53038358888067841, 2150719], 5, 1), ([], 17, 0)⟩,
  ⟨18049, ([], 13, 0), ([3793], 7, 1), ([], 17, 2)⟩,
  ⟨18059, ([9181, 4591], 7, 1), ([96052681], 11, 0), ([], 17, 0)⟩,
  ⟨18061, ([], 109, 0), ([3041], 3, 1), ([], 17, 0)⟩,
  ⟨18077, ([], 5, 1), ([], 233, 0), ([], 17, 0)⟩,
  ⟨18089, ([], 101, 0), ([], 97, 0), ([42293089], 5, 1)⟩,
  ⟨18097, ([], 5, 1), ([], 17, 2), ([7841], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered17900 : Covered censusCheck 17900 18100 :=
  packedSound censusCheck 17900 200 178903200445571394301527965937877388890307012318001129901916620821008699675180856637025727076918319524657531046235040990863655042240707203251039583610785883
    rows17900 (by decide +kernel)

private def rows18100 : List Row := [
  ⟨18119, ([], 181, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨18121, ([], 137, 0), ([15073, 7537, 3769], 5, 1), ([], 97, 0)⟩,
  ⟨18127, ([], 5, 1), ([4817], 3, 1), ([], 17, 0)⟩,
  ⟨18131, ([], 41, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨18133, ([], 5, 1), ([], 193, 0), ([], 17, 0)⟩,
  ⟨18143, ([], 5, 1), ([], 401, 0), ([1002241, 501121], 43, 0)⟩,
  ⟨18149, ([], 53, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨18169, ([], 13, 0), ([54487151464989361], 7, 1), ([], 193, 0)⟩,
  ⟨18181, ([3517], 1759, 0), ([], 17, 0), ([], 1249, 0)⟩,
  ⟨18191, ([12637], 71, 0), ([54751535040787681], 37, 0), ([5995461178645202469185539761140161], 7, 1)⟩,
  ⟨18199, ([], 397, 0), ([], 17, 0), ([6016587045809777841364060733287201, 9103581088549], 5, 1)⟩,
  ⟨18211, ([], 17, 0), ([], 113, 0), ([97157521], 7, 1)⟩,
  ⟨18217, ([], 5, 1), ([55065227475954961], 7, 1), ([], 17, 0)⟩,
  ⟨18223, ([], 5, 1), ([55137809048898721], 19, 1), ([6080355973425635249875707733074241], 7, 1)⟩,
  ⟨18229, ([], 29, 0), ([], 2089, 0), ([], 17, 0)⟩,
  ⟨18233, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨18251, ([166549501], 7, 1), ([], 257, 0), ([], 17, 0)⟩,
  ⟨18253, ([], 5, 1), ([55501793790548041], 7, 1), ([], 17, 0)⟩,
  ⟨18257, ([], 5, 1), ([], 89, 0), ([], 337, 0)⟩,
  ⟨18269, ([3581], 3, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨18287, ([], 5, 1), ([], 449, 0), ([], 17, 0)⟩,
  ⟨18289, ([], 61, 0), ([], 41, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered18100 : Covered censusCheck 18100 18300 :=
  packedSound censusCheck 18100 200 1612833477571999511628801146521048715375642006997835745439210702176810524158296607323486586245936057878908595218261736991591178814599651063239131530769179077
    rows18100 (by decide +kernel)

private def rows18300 : List Row := [
  ⟨18301, ([167463301], 19, 1), ([], 17, 0), ([], 593, 0)⟩,
  ⟨18307, ([], 5, 1), ([], 17, 0), ([], 353, 0)⟩,
  ⟨18311, ([], 29, 0), ([], 17, 0), ([626612020256017, 313306010128009], 5, 1)⟩,
  ⟨18313, ([], 5, 1), ([], 41, 0), ([], 401, 0)⟩,
  ⟨18329, ([167976121, 83988061], 277, 0), ([], 1609, 0), ([], 17, 0)⟩,
  ⟨18341, ([], 157, 0), ([], 17, 2), ([], 97, 0)⟩,
  ⟨18353, ([], 5, 1), ([56728103242873441, 12889], 5, 1), ([], 17, 0)⟩,
  ⟨18367, ([], 5, 1), ([56901394289631361, 6073, 3037], 7, 1), ([], 17, 0)⟩,
  ⟨18371, ([], 149, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨18379, ([168893821], 73, 0), ([], 17, 0), ([], 113, 0)⟩,
  ⟨18397, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨18401, ([169298401], 7, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨18413, ([], 5, 1), ([], 17, 0), ([6606423792494446664732299885276561], 61, 0)⟩,
  ⟨18427, ([], 5, 1), ([], 1481, 0), ([], 241, 0)⟩,
  ⟨18433, ([], 5, 1), ([57723691462594561, 931027281654751], 643, 0), ([], 17, 0)⟩,
  ⟨18439, ([], 13, 0), ([57798885145375921], 37, 0), ([], 17, 0)⟩,
  ⟨18443, ([], 5, 1), ([], 17, 0), ([31393], 11, 0)⟩,
  ⟨18451, ([12721, 6361, 3181], 37, 0), ([57949492876619401], 19, 1), ([], 17, 0)⟩,
  ⟨18457, ([], 5, 1), ([], 281, 0), ([], 17, 0)⟩,
  ⟨18461, ([], 29, 2), ([130052449], 5, 1), ([], 113, 0)⟩,
  ⟨18481, ([], 13, 0), ([], 17, 0), ([], 241, 0)⟩,
  ⟨18493, ([], 5, 1), ([58478938798060201, 23393179], 19, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered18300 : Covered censusCheck 18300 18500 :=
  packedSound censusCheck 18300 200 965734644435851133350906670664822967277963347973377821457468614040091875294824017268326844934549506374562408435442348037443576748310241155929788823062583776
    rows18300 (by decide +kernel)

private def rows18500 : List Row := [
  ⟨18503, ([], 5, 1), ([], 857, 0), ([], 17, 0)⟩,
  ⟨18517, ([], 5, 1), ([20571977], 3, 1), ([6910906493626446642295891413180721], 7, 1)⟩,
  ⟨18521, ([], 521, 0), ([], 17, 0), ([3017380369], 5, 1)⟩,
  ⟨18523, ([], 5, 1), ([], 1153, 0), ([], 17, 0)⟩,
  ⟨18539, ([171847261], 211, 0), ([], 17, 0), ([], 97, 2)⟩,
  ⟨18541, ([], 41, 0), ([6977], 3, 1), ([], 17, 0)⟩,
  ⟨18553, ([], 5, 1), ([2833], 13, 0), ([], 17, 0)⟩,
  ⟨18583, ([], 5, 1), ([], 17, 0), ([677297869872769], 5, 1)⟩,
  ⟨18587, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨18593, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨18617, ([], 5, 1), ([], 17, 0), ([501601], 17, 0)⟩,
  ⟨18637, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨18661, ([], 73, 0), ([82913], 3, 1), ([], 17, 0)⟩,
  ⟨18671, ([], 229, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨18679, ([], 17, 0), ([996857], 3, 1), ([14753], 3, 1)⟩,
  ⟨18691, ([], 37, 0), ([], 17, 0), ([392177], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered18500 : Covered censusCheck 18500 18700 :=
  packedSound censusCheck 18500 200 193385265724000118407513973002597050923377084549419845209673150932879090725040903457495103051909299079353714413560391181114037910937537094476803090566024102
    rows18500 (by decide +kernel)

private def rows18700 : List Row := [
  ⟨18701, ([], 197, 0), ([], 569, 0), ([], 1489, 0)⟩,
  ⟨18713, ([], 5, 1), ([], 521, 0), ([], 97, 0)⟩,
  ⟨18719, ([175200481], 19, 1), ([], 17, 0), ([16993], 29, 0)⟩,
  ⟨18731, ([175425181, 4561, 2281], 7, 1), ([1713769], 5, 1), ([], 17, 0)⟩,
  ⟨18743, ([], 5, 1), ([], 17, 0), ([], 1201, 0)⟩,
  ⟨18749, ([175762501], 19, 1), ([], 17, 0), ([7634750989372219596678227578050001], 211, 0)⟩,
  ⟨18757, ([], 5, 1), ([], 257, 0), ([], 17, 0)⟩,
  ⟨18773, ([], 5, 1), ([26641], 7, 1), ([], 17, 0)⟩,
  ⟨18787, ([], 5, 1), ([], 17, 0), ([], 433, 0)⟩,
  ⟨18793, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨18797, ([], 5, 1), ([105449], 3, 1), ([], 17, 0)⟩,
  ⟨18803, ([], 5, 1), ([34066873], 107, 0), ([7928299121], 3, 1)⟩,
  ⟨18839, ([], 37, 0), ([36913, 18457], 11, 0), ([], 17, 0)⟩,
  ⟨18859, ([177830941], 103, 0), ([17881, 8941], 17, 0), ([], 17, 0)⟩,
  ⟨18869, ([], 41, 2), ([24473], 3, 1), ([], 433, 0)⟩,
  ⟨18899, ([], 61, 0), ([63785990583592201], 1051, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered18700 : Covered censusCheck 18700 18900 :=
  packedSound censusCheck 18700 200 5099681363336458703670432119213703615071973063190579217130735424931294068299083904221857169606345392959281748521258764891063875837725889300193249419655660
    rows18700 (by decide +kernel)

private def rows18900 : List Row := [
  ⟨18911, ([178812961], 1009, 0), ([2969], 3, 1), ([], 17, 0)⟩,
  ⟨18913, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨18917, ([], 5, 1), ([], 73, 0), ([], 193, 0)⟩,
  ⟨18919, ([], 373, 0), ([], 17, 2), ([], 113, 0)⟩,
  ⟨18947, ([], 5, 1), ([], 17, 0), ([8209], 5, 1)⟩,
  ⟨18959, ([], 13, 0), ([], 1697, 0), ([894689], 3, 1)⟩,
  ⟨18973, ([], 5, 1), ([], 433, 0), ([8395722160733174234576141777340241, 4197861080366587117288070888670121, 11197501421947], 1013, 0)⟩,
  ⟨18979, ([2381], 3, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨19001, ([], 13, 0), ([3457], 19, 1), ([], 17, 0)⟩,
  ⟨19009, ([180671041, 90335521], 29, 0), ([], 89, 0), ([], 17, 2)⟩,
  ⟨19013, ([], 5, 1), ([104561], 3, 1), ([], 17, 0)⟩,
  ⟨19031, ([181089481], 7, 1), ([], 17, 0), ([], 1217, 0)⟩,
  ⟨19037, ([], 5, 1), ([2729], 3, 1), ([], 17, 0)⟩,
  ⟨19051, ([181470301], 13, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨19069, ([2593], 1297, 0), ([], 241, 0), ([], 17, 0)⟩,
  ⟨19073, ([], 5, 1), ([], 1249, 0), ([2689], 5, 1)⟩,
  ⟨19079, ([], 13, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨19081, ([], 1697, 0), ([263022769], 5, 1), ([], 17, 0)⟩,
  ⟨19087, ([], 5, 1), ([], 761, 0), ([], 449, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered18900 : Covered censusCheck 18900 19100 :=
  packedSound censusCheck 18900 200 3418428372749560536358861243369749303272805653076921935019495640839736459747075218003784678640807405895526433016798257795968607690541230956520453749513330847
    rows18900 (by decide +kernel)

private def rows19100 : List Row := [
  ⟨19121, ([], 17, 0), ([66836301629497441], 7, 1), ([], 97, 0)⟩,
  ⟨19139, ([], 1181, 0), ([], 137, 0), ([], 17, 2)⟩,
  ⟨19141, ([], 13, 0), ([], 113, 0), ([3140373937], 13, 0)⟩,
  ⟨19157, ([], 5, 1), ([], 17, 0), ([], 193, 0)⟩,
  ⟨19163, ([], 5, 1), ([], 881, 0), ([9092388858555543877698533020552561], 61, 0)⟩,
  ⟨19181, ([], 29, 0), ([67679164029799561, 33839582014899781], 11, 0), ([], 17, 0)⟩,
  ⟨19183, ([], 5, 1), ([1286657], 3, 1), ([], 17, 0)⟩,
  ⟨19207, ([], 5, 1), ([68046869435252401], 19, 1), ([], 17, 0)⟩,
  ⟨19211, ([184531261, 92265631], 1213, 0), ([], 257, 0), ([2161], 23, 0)⟩,
  ⟨19213, ([], 5, 1), ([204857], 3, 1), ([], 17, 0)⟩,
  ⟨19219, ([], 13, 0), ([], 17, 0), ([2076834961], 73, 0)⟩,
  ⟨19231, ([], 17, 0), ([68387617789556161, 12641371], 409, 0), ([66721], 73, 0)⟩,
  ⟨19237, ([], 5, 1), ([68473004462492281, 33211], 19, 1), ([], 17, 0)⟩,
  ⟨19249, ([2777], 3, 1), ([367369], 5, 1), ([], 17, 0)⟩,
  ⟨19259, ([], 257, 0), ([], 17, 0), ([625777], 139, 0)⟩,
  ⟨19267, ([], 5, 1), ([], 41, 2), ([], 17, 0)⟩,
  ⟨19273, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨19289, ([2677], 13, 0), ([], 409, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered19100 : Covered censusCheck 19100 19300 :=
  packedSound censusCheck 19100 200 217527732643282076046928318025477845974026962682213480561273589993086414181202839964735096884723653448547427141253103047684106187421282238718598783730064776
    rows19100 (by decide +kernel)

private def rows19300 : List Row := [
  ⟨19301, ([], 101, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨19309, ([186418741, 93209371], 1999, 0), ([], 193, 0), ([], 17, 0)⟩,
  ⟨19319, ([3617], 3, 1), ([4177], 2089, 0), ([], 17, 0)⟩,
  ⟨19333, ([], 5, 1), ([69850096124591161, 8389], 5, 1), ([9758071857229250117751546549473521, 55931745254071], 79, 0)⟩,
  ⟨19373, ([], 5, 1), ([], 2089, 0), ([], 17, 0)⟩,
  ⟨19379, ([187772821, 93886411], 659, 0), ([], 41, 0), ([], 353, 0)⟩,
  ⟨19381, ([], 193, 0), ([2833], 13, 0), ([], 401, 0)⟩,
  ⟨19387, ([], 5, 1), ([44017], 13, 0), ([], 17, 0)⟩,
  ⟨19391, ([], 13, 0), ([431369], 3, 1), ([], 17, 0)⟩,
  ⟨19403, ([], 5, 1), ([70867243266767641], 67, 0), ([], 17, 2)⟩,
  ⟨19417, ([], 5, 1), ([153529], 5, 1), ([], 17, 0)⟩,
  ⟨19421, ([], 53, 0), ([6793], 43, 0), ([], 17, 0)⟩,
  ⟨19423, ([], 5, 1), ([], 17, 0), ([1243421160158273], 3, 1)⟩,
  ⟨19427, ([], 5, 1), ([25654169], 3, 1), ([], 97, 0)⟩,
  ⟨19429, ([188743021], 13, 0), ([], 17, 0), ([], 193, 0)⟩,
  ⟨19433, ([], 5, 1), ([], 17, 0), ([], 673, 0)⟩,
  ⟨19441, ([], 653, 0), ([904489], 5, 1), ([], 17, 0)⟩,
  ⟨19447, ([], 5, 1), ([], 97, 0), ([], 401, 0)⟩,
  ⟨19457, ([], 5, 1), ([], 17, 0), ([230667233], 3, 1)⟩,
  ⟨19463, ([], 5, 1), ([], 17, 0), ([], 929, 0)⟩,
  ⟨19469, ([], 13, 0), ([], 73, 0), ([], 929, 0)⟩,
  ⟨19471, ([], 29, 0), ([71865926919932641], 7, 1), ([], 17, 0)⟩,
  ⟨19477, ([], 5, 1), ([71954549982376921], 19, 1), ([], 17, 0)⟩,
  ⟨19483, ([], 5, 1), ([], 521, 0), ([40897], 11, 2)⟩,
  ⟨19489, ([], 197, 0), ([], 41, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered19300 : Covered censusCheck 19300 19500 :=
  packedSound censusCheck 19300 200 1076997443875942691810222772176572152749285866200764538107062019299891737215983679865063534356807063686174104400522326012579187218630040034944915299432113328
    rows19300 (by decide +kernel)

private def rows19500 : List Row := [
  ⟨19501, ([190144501, 95072251], 11, 0), ([], 17, 0), ([], 113, 0)⟩,
  ⟨19507, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨19531, ([], 13, 0), ([], 17, 0), ([12229073], 3, 1)⟩,
  ⟨19541, ([190925341, 3079441, 1539721], 19, 1), ([], 17, 0), ([2274017], 3, 1)⟩,
  ⟨19543, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨19553, ([], 5, 1), ([], 641, 0), ([], 17, 0)⟩,
  ⟨19559, ([191277241], 13, 2), ([], 17, 0), ([2657], 3, 1)⟩,
  ⟨19571, ([], 17, 0), ([], 41, 0), ([], 1409, 0)⟩,
  ⟨19577, ([], 5, 1), ([10177], 7, 1), ([], 17, 2)⟩,
  ⟨19583, ([], 5, 1), ([73533781450172161], 7, 1), ([2801], 3, 1)⟩,
  ⟨19597, ([], 5, 1), ([], 2081, 0), ([], 113, 0)⟩,
  ⟨19603, ([], 5, 1), ([], 17, 0), ([10903108242857668215546819852424081, 9786991099], 5, 1)⟩,
  ⟨19609, ([], 13, 0), ([], 17, 0), ([10929834263592060030935163642132961], 7, 1)⟩,
  ⟨19661, ([], 13, 0), ([], 17, 0), ([], 257, 0)⟩,
  ⟨19681, ([193670881], 43, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨19687, ([], 5, 1), ([], 137, 0), ([2161], 23, 0)⟩,
  ⟨19697, ([], 5, 1), ([75261062289366241], 37, 0), ([], 17, 0)⟩,
  ⟨19699, ([], 17, 0), ([7753, 3877], 7, 1), ([], 97, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered19500 : Covered censusCheck 19500 19700 :=
  packedSound censusCheck 19500 200 180148981081711742336438285485582942062332474455056704549116627349213366501543983296259298263482989887774193977789387017516726940020738110175855775461474
    rows19500 (by decide +kernel)

private def rows19700 : List Row := [
  ⟨19709, ([194222341, 4021], 2011, 0), ([75444635098595881], 7, 1), ([], 17, 0)⟩,
  ⟨19717, ([], 5, 1), ([30697, 15349], 5, 1), ([], 17, 2)⟩,
  ⟨19727, ([], 5, 1), ([75720623720605921], 61, 0), ([], 17, 2)⟩,
  ⟨19739, ([], 13, 0), ([], 17, 0), ([5229569], 3, 1)⟩,
  ⟨19751, ([195051001, 97525501, 48762751, 12289], 5, 1), ([76089785592102001], 7, 1), ([], 17, 0)⟩,
  ⟨19753, ([], 5, 1), ([51769], 5, 1), ([11588694500699387069571107806901281], 103, 0)⟩,
  ⟨19759, ([195209041], 7, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨19763, ([], 5, 1), ([], 17, 0), ([232961], 3, 1)⟩,
  ⟨19777, ([], 5, 1), ([76491232453806721], 19, 1), ([], 17, 0)⟩,
  ⟨19793, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨19801, ([], 17, 0), ([182713], 7, 1), ([20369], 3, 1)⟩,
  ⟨19813, ([], 5, 1), ([], 17, 0), ([50129], 3, 1)⟩,
  ⟨19819, ([], 29, 0), ([], 113, 0), ([], 17, 0)⟩,
  ⟨19841, ([], 1493, 0), ([], 17, 0), ([], 1361, 0)⟩,
  ⟨19843, ([], 5, 1), ([], 673, 0), ([], 337, 0)⟩,
  ⟨19853, ([], 5, 1), ([], 257, 0), ([], 17, 0)⟩,
  ⟨19861, ([], 149, 0), ([77799077961890521, 2251], 563, 0), ([], 17, 0)⟩,
  ⟨19867, ([], 5, 1), ([77893132850970361], 991, 0), ([], 17, 0)⟩,
  ⟨19889, ([197786161], 19, 1), ([11969], 3, 1), ([12242597922617757056309567258907841], 7, 1)⟩,
  ⟨19891, ([], 181, 0), ([], 281, 0), ([12252450128450161087294556274930961], 43, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered19700 : Covered censusCheck 19700 19900 :=
  packedSound censusCheck 19700 200 299601670493006099502087514758352747662131923964531949638714000036538602869070023079658068977766558016051813770706931938940385149975910823929230272471427909
    rows19700 (by decide +kernel)

private def rows19900 : List Row := [
  ⟨19913, ([], 5, 1), ([78617056488524881, 465781, 232891], 11, 0), ([], 17, 0)⟩,
  ⟨19919, ([198383281], 397, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨19927, ([], 5, 1), ([5737], 19, 1), ([], 17, 0)⟩,
  ⟨19937, ([], 5, 1), ([78996752805996481, 7927], 991, 0), ([], 769, 0)⟩,
  ⟨19949, ([], 37, 0), ([], 17, 0), ([12541198648278338411217715344205201], 1399, 0)⟩,
  ⟨19961, ([45557], 3, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨19963, ([], 5, 1), ([], 1697, 0), ([], 17, 0)⟩,
  ⟨19973, ([], 5, 1), ([], 17, 0), ([126770081], 3, 1)⟩,
  ⟨19979, ([], 17, 2), ([], 977, 0), ([12692874307302579241522209428149681, 14703127], 11, 0)⟩,
  ⟨19991, ([], 89, 0), ([], 569, 0), ([43666227713], 3, 1)⟩,
  ⟨19993, ([], 5, 1), ([210601], 7, 1), ([], 1777, 0)⟩,
  ⟨19997, ([], 5, 1), ([], 433, 0), ([], 17, 0)⟩,
  ⟨20011, ([], 37, 0), ([], 17, 0), ([12856428535339625685346300680859441], 7, 1)⟩,
  ⟨20021, ([200420221], 1297, 0), ([1719919417], 7, 1), ([], 17, 0)⟩,
  ⟨20023, ([], 5, 1), ([629113], 73, 0), ([], 17, 0)⟩,
  ⟨20029, ([], 73, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨20047, ([], 5, 1), ([2593], 1297, 0), ([], 241, 0)⟩,
  ⟨20051, ([], 13, 0), ([], 17, 2), ([], 769, 0)⟩,
  ⟨20063, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨20071, ([], 149, 0), ([6833], 3, 1), ([], 17, 0)⟩,
  ⟨20089, ([], 101, 0), ([81433533430131121], 61, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered19900 : Covered censusCheck 19900 20100 :=
  packedSound censusCheck 19900 200 4471073547979244334763030802316782851500298633813240473971330354049282641678441756271801303332705608922273540830991173620846299111472922701325283668724782781
    rows19900 (by decide +kernel)

private def rows20100 : List Row := [
  ⟨20101, ([], 97, 0), ([12433, 6217, 3109], 5, 1), ([], 17, 0)⟩,
  ⟨20107, ([], 5, 1), ([], 409, 0), ([385425217, 192712609], 5, 1)⟩,
  ⟨20113, ([], 5, 1), ([], 17, 0), ([], 433, 0)⟩,
  ⟨20117, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨20123, ([], 5, 1), ([], 1657, 0), ([], 17, 0)⟩,
  ⟨20129, ([], 13, 0), ([], 97, 0), ([], 241, 0)⟩,
  ⟨20143, ([], 5, 1), ([], 17, 0), ([33328961], 3, 1)⟩,
  ⟨20147, ([], 5, 1), ([], 17, 0), ([6833], 3, 1)⟩,
  ⟨20149, ([], 17, 0), ([], 137, 0), ([], 97, 0)⟩,
  ⟨20161, ([], 173, 0), ([9001], 7, 1), ([], 337, 0)⟩,
  ⟨20173, ([], 5, 1), ([82804122356552521, 16333, 8167], 1021, 0), ([], 17, 0)⟩,
  ⟨20177, ([], 5, 1), ([], 17, 0), ([13734813172399142749845052893215041], 37, 0)⟩,
  ⟨20183, ([], 5, 1), ([], 113, 0), ([], 401, 0)⟩,
  ⟨20201, ([], 29, 0), ([13049], 3, 1), ([], 17, 0)⟩,
  ⟨20219, ([], 577, 0), ([83561974488488761], 7, 1), ([], 17, 0)⟩,
  ⟨20231, ([204646681], 19, 1), ([], 73, 0), ([32790080260849], 5, 1)⟩,
  ⟨20233, ([], 5, 1), ([12553, 6277], 43, 0), ([], 17, 0)⟩,
  ⟨20249, ([], 13, 0), ([], 17, 0), ([], 401, 0)⟩,
  ⟨20261, ([], 1229, 0), ([886969], 5, 1), ([], 17, 0)⟩,
  ⟨20269, ([], 53, 0), ([], 809, 0), ([], 17, 0)⟩,
  ⟨20287, ([], 5, 1), ([], 1609, 0), ([], 17, 0)⟩,
  ⟨20297, ([], 5, 1), ([], 449, 0), ([25793], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered20100 : Covered censusCheck 20100 20300 :=
  packedSound censusCheck 20100 200 2679694018960437609134681595997535387837833281630214258901842627699138590676706779884336215519594945613011505834470497068312547632620208383259214609685466363
    rows20100 (by decide +kernel)

private def rows20300 : List Row := [
  ⟨20323, ([], 5, 1), ([], 17, 0), ([14550319896055417478195624361929041], 7, 1)⟩,
  ⟨20327, ([], 5, 1), ([], 449, 0), ([], 17, 0)⟩,
  ⟨20333, ([], 5, 1), ([], 41, 0), ([17844721], 7, 1)⟩,
  ⟨20341, ([], 29, 0), ([], 17, 0), ([], 1153, 0)⟩,
  ⟨20347, ([], 5, 1), ([], 17, 0), ([3089], 3, 1)⟩,
  ⟨20353, ([], 5, 1), ([], 401, 0), ([221953, 110977], 7, 1)⟩,
  ⟨20357, ([], 5, 1), ([], 17, 0), ([2593], 1297, 0)⟩,
  ⟨20359, ([207244441], 127, 0), ([3617], 3, 1), ([], 17, 0)⟩,
  ⟨20369, ([], 149, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨20389, ([], 13, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨20393, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨20399, ([], 29, 0), ([86577594720439201, 84140743], 67, 0), ([], 673, 0)⟩,
  ⟨20407, ([], 5, 1), ([], 233, 0), ([], 17, 0)⟩,
  ⟨20411, ([], 373, 0), ([4292161], 7, 1), ([], 17, 0)⟩,
  ⟨20431, ([], 13, 0), ([6089], 3, 1), ([], 17, 0)⟩,
  ⟨20441, ([], 13, 0), ([49705441, 24852721], 19, 1), ([], 17, 0)⟩,
  ⟨20443, ([], 5, 1), ([], 17, 0), ([15252008317242621506466957628230001], 43, 0)⟩,
  ⟨20477, ([], 5, 1), ([], 17, 0), ([9041], 3, 1)⟩,
  ⟨20479, ([], 829, 0), ([2639353], 71, 0), ([], 17, 2)⟩,
  ⟨20483, ([], 5, 1), ([], 17, 0), ([17137], 19, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered20300 : Covered censusCheck 20300 20500 :=
  packedSound censusCheck 20300 200 304430650242983692897486058332052636269259387341119090522824645618179979559820243725697745326268727116362823071934581654187007325356905027722870567778278494
    rows20300 (by decide +kernel)

private def rows20500 : List Row := [
  ⟨20507, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨20509, ([], 13, 0), ([], 137, 0), ([], 17, 0)⟩,
  ⟨20521, ([13877], 3, 1), ([], 17, 0), ([], 1201, 0)⟩,
  ⟨20533, ([], 5, 1), ([], 313, 0), ([], 17, 0)⟩,
  ⟨20543, ([], 5, 1), ([], 617, 0), ([], 17, 0)⟩,
  ⟨20549, ([], 17, 0), ([], 401, 0), ([366781323185041, 21419], 3, 1)⟩,
  ⟨20551, ([], 113, 0), ([], 17, 0), ([151153, 75577], 23, 0)⟩,
  ⟨20563, ([], 5, 1), ([79490729], 3, 1), ([], 17, 0)⟩,
  ⟨20593, ([], 5, 1), ([9143633], 3, 1), ([], 17, 0)⟩,
  ⟨20599, ([212159401], 7, 1), ([5801], 3, 1), ([], 17, 0)⟩,
  ⟨20611, ([], 1217, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨20627, ([], 5, 1), ([108457], 7, 1), ([], 17, 0)⟩,
  ⟨20639, ([], 13, 0), ([2689], 5, 1), ([], 113, 0)⟩,
  ⟨20641, ([6661, 3331], 7, 1), ([1718593, 859297], 11, 0), ([], 17, 0)⟩,
  ⟨20663, ([], 5, 1), ([], 17, 0), ([4721], 3, 1)⟩,
  ⟨20681, ([213851881, 3499], 5, 1), ([], 17, 0), ([346104289], 5, 1)⟩,
  ⟨20693, ([], 5, 1), ([26619713], 3, 1), ([3058466513], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered20500 : Covered censusCheck 20500 20700 :=
  packedSound censusCheck 20500 200 540999200092577613394296645381754415215395142954226893296510075061076859849093669278733076235872841867426583112562654443096367526480100633306273430687515630
    rows20500 (by decide +kernel)

private def rows20700 : List Row := [
  ⟨20707, ([], 5, 1), ([110569], 5, 1), ([], 577, 0)⟩,
  ⟨20717, ([], 5, 1), ([285697], 7, 1), ([], 17, 0)⟩,
  ⟨20719, ([], 17, 0), ([], 41, 0), ([], 113, 0)⟩,
  ⟨20731, ([2477], 3, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨20743, ([], 5, 1), ([], 41, 0), ([], 17, 2)⟩,
  ⟨20747, ([], 5, 1), ([92638439795942041], 199, 0), ([], 17, 0)⟩,
  ⟨20749, ([2549], 3, 1), ([], 17, 0), ([146609], 3, 1)⟩,
  ⟨20753, ([], 5, 1), ([], 257, 0), ([14369], 3, 1)⟩,
  ⟨20759, ([], 73, 0), ([], 17, 0), ([29633], 3, 1)⟩,
  ⟨20771, ([], 89, 0), ([93067838440491241], 1741, 0), ([], 17, 0)⟩,
  ⟨20773, ([], 5, 1), ([], 41, 0), ([857960868433, 37313], 3, 1)⟩,
  ⟨20789, ([12973], 13, 0), ([], 17, 0), ([17443707603208419326451646553112241], 547, 0)⟩,
  ⟨20807, ([], 5, 1), ([], 401, 0), ([17564902430128386638681711360700001], 727, 0)⟩,
  ⟨20809, ([18089], 3, 1), ([], 337, 0), ([], 257, 0)⟩,
  ⟨20849, ([27397], 19, 1), ([94473699379000801], 7, 1), ([], 17, 0)⟩,
  ⟨20857, ([], 5, 1), ([], 17, 0), ([], 113, 0)⟩,
  ⟨20873, ([], 5, 1), ([], 233, 0), ([], 17, 2)⟩,
  ⟨20879, ([], 1321, 0), ([4073], 3, 1), ([], 17, 0)⟩,
  ⟨20887, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨20897, ([], 5, 1), ([], 353, 0), ([850433], 3, 1)⟩,
  ⟨20899, ([], 13, 0), ([26681], 3, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered20700 : Covered censusCheck 20700 20900 :=
  packedSound censusCheck 20700 200 152126207570179138714742339874658955045456963008888858775891397798584180827161237742678820214551436820342328174222415323377461003219566178421506865374212
    rows20700 (by decide +kernel)

private def rows20900 : List Row := [
  ⟨20903, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨20921, ([], 29, 0), ([19545481], 11, 0), ([], 17, 0)⟩,
  ⟨20929, ([219011521], 1009, 0), ([], 17, 0), ([5009], 3, 1)⟩,
  ⟨20939, ([219220861], 7, 1), ([96115571356720921, 48057785678360461], 193, 0), ([], 17, 2)⟩,
  ⟨20947, ([], 5, 1), ([96262544058111241], 7, 1), ([], 17, 0)⟩,
  ⟨20959, ([12553, 6277], 43, 0), ([], 17, 0), ([1315830670577], 3, 1)⟩,
  ⟨20963, ([], 5, 1), ([], 17, 2), ([18646506590231122396455571726554961], 19, 1)⟩,
  ⟨20981, ([220101181], 7, 1), ([], 449, 0), ([], 17, 0)⟩,
  ⟨20983, ([], 5, 1), ([9433], 53, 0), ([], 17, 0)⟩,
  ⟨21001, ([], 41, 0), ([32789017, 16394509], 5, 1), ([], 17, 0)⟩,
  ⟨21011, ([], 53, 0), ([], 449, 0), ([], 241, 0)⟩,
  ⟨21013, ([], 5, 1), ([97481509679288281], 1741, 0), ([2581767521], 3, 1)⟩,
  ⟨21017, ([], 5, 1), ([97555756553387761], 7, 1), ([], 17, 0)⟩,
  ⟨21019, ([7069], 5, 1), ([], 41, 2), ([], 17, 0)⟩,
  ⟨21023, ([], 5, 1), ([59707289], 3, 1), ([], 17, 0)⟩,
  ⟨21031, ([], 241, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨21059, ([], 17, 2), ([98337911994976681], 7, 1), ([], 881, 0)⟩,
  ⟨21061, ([], 137, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨21067, ([], 5, 1), ([], 233, 0), ([], 97, 0)⟩,
  ⟨21089, ([], 1993, 0), ([], 17, 0), ([], 113, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered20900 : Covered censusCheck 20900 21100 :=
  packedSound censusCheck 20900 200 207869597967416926943333929351091367575820142891591449600207246358448465991429043779269747440712286629818885867979121962037840822294079056944115080817249414
    rows20900 (by decide +kernel)

private def rows21100 : List Row := [
  ⟨21101, ([], 17, 0), ([], 41, 0), ([], 193, 0)⟩,
  ⟨21107, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨21121, ([], 37, 0), ([], 1289, 0), ([], 17, 0)⟩,
  ⟨21139, ([], 569, 0), ([], 17, 0), ([], 593, 0)⟩,
  ⟨21143, ([], 5, 1), ([], 1777, 0), ([], 17, 0)⟩,
  ⟨21149, ([], 193, 0), ([], 113, 0), ([120689], 3, 1)⟩,
  ⟨21157, ([], 5, 1), ([], 17, 0), ([1054993], 19, 1)⟩,
  ⟨21163, ([], 5, 1), ([], 17, 0), ([2355233], 3, 1)⟩,
  ⟨21169, ([], 13, 0), ([100408707336843361], 151, 0), ([], 641, 0)⟩,
  ⟨21179, ([], 109, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨21187, ([], 5, 1), ([], 193, 0), ([], 17, 0)⟩,
  ⟨21191, ([29633], 3, 1), ([], 17, 0), ([], 337, 0)⟩,
  ⟨21193, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨21211, ([], 13, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨21221, ([], 13, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨21227, ([], 5, 1), ([101513659472104921], 7, 1), ([], 17, 0)⟩,
  ⟨21247, ([], 5, 1), ([101896783675415041], 373, 0), ([], 17, 0)⟩,
  ⟨21269, ([], 29, 0), ([], 17, 0), ([997216177], 19, 1)⟩,
  ⟨21277, ([], 5, 1), ([102473502075855721], 7, 1), ([], 17, 0)⟩,
  ⟨21283, ([], 5, 1), ([], 89, 0), ([], 401, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered21100 : Covered censusCheck 21100 21300 :=
  packedSound censusCheck 21100 200 1255641238958349149343670756309402190474348172020452804238964781686464496071020712183842943352778907438633406606316529770060610151231349722683309157223058202
    rows21100 (by decide +kernel)

private def rows21300 : List Row := [
  ⟨21313, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨21317, ([], 5, 1), ([], 41, 0), ([], 113, 0)⟩,
  ⟨21319, ([5521], 11, 0), ([103285016374528561], 7, 1), ([], 241, 0)⟩,
  ⟨21323, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨21341, ([], 13, 0), ([103712013900117481, 562495447], 229, 0), ([], 17, 0)⟩,
  ⟨21347, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨21377, ([], 5, 1), ([], 17, 0), ([], 337, 0)⟩,
  ⟨21379, ([], 337, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨21383, ([], 5, 1), ([104530865945085361, 52265432972542681, 6269], 3, 1), ([], 17, 0)⟩,
  ⟨21391, ([228787441], 13, 0), ([104687385861082081], 43, 2), ([], 17, 0)⟩,
  ⟨21397, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨21401, ([], 617, 0), ([], 17, 0), ([6865361], 3, 1)⟩,
  ⟨21407, ([], 5, 1), ([], 593, 0), ([], 929, 0)⟩,
  ⟨21419, ([], 13, 0), ([], 241, 0), ([], 97, 0)⟩,
  ⟨21433, ([], 5, 1), ([3597017], 3, 1), ([], 353, 0)⟩,
  ⟨21467, ([], 5, 1), ([539993], 3, 1), ([], 433, 0)⟩,
  ⟨21481, ([], 13, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨21487, ([], 5, 1), ([], 41, 0), ([], 193, 0)⟩,
  ⟨21491, ([], 37, 0), ([10735849], 5, 1), ([], 17, 0)⟩,
  ⟨21493, ([], 5, 1), ([48744401], 3, 1), ([], 17, 0)⟩,
  ⟨21499, ([231103501], 7, 1), ([], 137, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered21300 : Covered censusCheck 21300 21500 :=
  packedSound censusCheck 21300 200 14614546177141395178580318590695707293853917887721441185187155975595052205829966248313559339910656572332227121308059079960185274094636956844446081550992133
    rows21300 (by decide +kernel)

private def rows21500 : List Row := [
  ⟨21503, ([], 5, 1), ([], 17, 0), ([815569], 5, 1)⟩,
  ⟨21517, ([], 5, 1), ([107175836982050761, 11497, 5749], 5, 1), ([], 17, 2)⟩,
  ⟨21521, ([231576721], 13, 0), ([248569], 5, 1), ([], 401, 0)⟩,
  ⟨21523, ([], 5, 1), ([1061897], 3, 1), ([2773633], 359, 0)⟩,
  ⟨21529, ([231748921], 739, 0), ([6961], 59, 2), ([], 17, 0)⟩,
  ⟨21557, ([], 5, 1), ([], 73, 0), ([], 593, 0)⟩,
  ⟨21559, ([], 13, 0), ([10177], 7, 1), ([], 17, 0)⟩,
  ⟨21563, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨21569, ([], 17, 0), ([], 41, 0), ([], 353, 0)⟩,
  ⟨21577, ([], 5, 1), ([], 281, 0), ([38386849], 5, 1)⟩,
  ⟨21587, ([], 5, 1), ([487489], 5, 1), ([], 17, 0)⟩,
  ⟨21589, ([233042461, 116521231, 7282577], 3, 1), ([108617576791788121, 1306519], 5, 1), ([], 193, 0)⟩,
  ⟨21599, ([], 1097, 0), ([], 17, 0), ([12113], 3, 1)⟩,
  ⟨21601, ([], 13, 0), ([], 113, 0), ([], 17, 0)⟩,
  ⟨21611, ([], 13, 0), ([], 409, 0), ([4783610033], 3, 1)⟩,
  ⟨21613, ([], 5, 1), ([], 857, 0), ([], 17, 0)⟩,
  ⟨21617, ([], 5, 1), ([142537], 19, 1), ([], 17, 0)⟩,
  ⟨21647, ([], 5, 1), ([3449], 3, 1), ([], 17, 0)⟩,
  ⟨21649, ([], 149, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨21661, ([], 89, 0), ([110073813733782121], 7, 1), ([], 17, 0)⟩,
  ⟨21673, ([], 5, 1), ([], 17, 0), ([200735729], 3, 1)⟩,
  ⟨21683, ([], 5, 1), ([], 17, 0), ([34129], 5, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered21500 : Covered censusCheck 21500 21700 :=
  packedSound censusCheck 21500 200 203043982597689414228115888372413021752967654188877352066638115791376006066869539514918363769105775759353493750931587785726091575336033335293594117805837244
    rows21500 (by decide +kernel)

private def rows21700 : List Row := [
  ⟨21701, ([], 181, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨21713, ([], 5, 1), ([111134611024594081, 55567305512297041], 53, 0), ([], 1361, 0)⟩,
  ⟨21727, ([], 5, 1), ([], 41, 0), ([], 881, 0)⟩,
  ⟨21737, ([], 5, 1), ([271849], 5, 1), ([], 17, 0)⟩,
  ⟨21739, ([], 17, 0), ([111667875710671321], 7, 1), ([14955658097], 3, 1)⟩,
  ⟨21751, ([236553001], 19, 1), ([], 17, 0), ([], 1153, 0)⟩,
  ⟨21757, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨21767, ([], 5, 1), ([383633], 3, 1), ([], 17, 0)⟩,
  ⟨21773, ([], 5, 1), ([], 137, 0), ([26993], 3, 1)⟩,
  ⟨21787, ([], 5, 1), ([112657403618905081], 7, 1), ([], 17, 0)⟩,
  ⟨21799, ([], 37, 0), ([], 601, 0), ([], 17, 0)⟩,
  ⟨21803, ([], 5, 1), ([], 17, 0), ([667350052001], 3, 1)⟩,
  ⟨21817, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨21821, ([], 41, 0), ([11297057], 3, 1), ([], 17, 0)⟩,
  ⟨21839, ([], 89, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨21841, ([], 17, 0), ([], 257, 0), ([], 1553, 0)⟩,
  ⟨21851, ([], 157, 0), ([58772561], 3, 1), ([], 17, 0)⟩,
  ⟨21859, ([], 53, 0), ([26849], 3, 1), ([], 17, 0)⟩,
  ⟨21863, ([], 5, 1), ([240763489], 5, 1), ([25819489], 5, 1)⟩,
  ⟨21871, ([], 13, 2), ([], 17, 0), ([3329], 3, 1)⟩,
  ⟨21881, ([], 197, 0), ([], 17, 0), ([20897], 3, 1)⟩,
  ⟨21893, ([], 5, 1), ([114865898111647801], 7, 1), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered21700 : Covered censusCheck 21700 21900 :=
  packedSound censusCheck 21700 200 3041912964118300553832127754150587663468782433298358377476505827391186377769358374660314333632654150681615079320794573715496744547072296615789947195346491748
    rows21700 (by decide +kernel)

private def rows21900 : List Row := [
  ⟨21911, ([240045961], 19, 1), ([], 17, 0), ([], 881, 0)⟩,
  ⟨21929, ([240440521], 7, 1), ([4904233], 293, 0), ([], 1889, 0)⟩,
  ⟨21937, ([], 5, 1), ([21728297], 3, 1), ([], 17, 0)⟩,
  ⟨21943, ([], 5, 1), ([3930841], 17, 0), ([249449312927473], 11, 0)⟩,
  ⟨21961, ([], 773, 0), ([], 137, 0), ([], 17, 0)⟩,
  ⟨21977, ([], 5, 1), ([116638959572791921], 7, 1), ([3169], 5, 1)⟩,
  ⟨21991, ([], 13, 0), ([], 113, 0), ([], 17, 0)⟩,
  ⟨21997, ([], 5, 1), ([2297], 3, 1), ([], 577, 0)⟩,
  ⟨22003, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨22013, ([], 5, 1), ([], 17, 0), ([27567911952293971340052172061361361], 7, 1)⟩,
  ⟨22027, ([], 5, 1), ([117704051374317721], 127, 0), ([], 17, 0)⟩,
  ⟨22031, ([8693], 3, 1), ([], 41, 0), ([], 97, 0)⟩,
  ⟨22037, ([], 5, 1), ([372049], 5, 1), ([], 17, 0)⟩,
  ⟨22039, ([242858761, 121429381, 60714691], 383, 0), ([117960755103192721], 7, 1), ([], 17, 2)⟩,
  ⟨22051, ([], 109, 0), ([], 17, 0), ([], 337, 0)⟩,
  ⟨22063, ([], 5, 1), ([480209], 3, 1), ([], 17, 0)⟩,
  ⟨22067, ([], 5, 1), ([], 137, 0), ([623556772613057], 3, 1)⟩,
  ⟨22073, ([], 5, 1), ([], 617, 0), ([], 17, 0)⟩,
  ⟨22079, ([], 13, 0), ([], 113, 0), ([], 2017, 0)⟩,
  ⟨22091, ([], 229, 0), ([], 17, 0), ([], 1201, 0)⟩,
  ⟨22093, ([], 5, 1), ([], 449, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered21900 : Covered censusCheck 21900 22100 :=
  packedSound censusCheck 21900 200 569836716223640665351918271729484501691150895841468020879568676058137222224520832230386516494199206518316078807848433001777048933224027920494859732216270104
    rows21900 (by decide +kernel)

private def rows22100 : List Row := [
  ⟨22109, ([], 101, 0), ([], 17, 0), ([395537], 3, 1)⟩,
  ⟨22111, ([], 373, 0), ([96350825561], 3, 1), ([], 17, 0)⟩,
  ⟨22123, ([], 5, 1), ([], 233, 0), ([], 17, 0)⟩,
  ⟨22129, ([], 101, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨22133, ([], 5, 1), ([119986156100478361], 19, 1), ([9034345249], 5, 1)⟩,
  ⟨22147, ([], 5, 1), ([], 233, 0), ([28939381801666533925631273464720081, 709070439928489], 5, 1)⟩,
  ⟨22153, ([], 5, 1), ([], 17, 0), ([], 1361, 0)⟩,
  ⟨22157, ([], 5, 1), ([], 337, 0), ([], 17, 0)⟩,
  ⟨22159, ([4201], 11, 0), ([], 17, 0), ([3697], 43, 2)⟩,
  ⟨22171, ([245776621], 7, 1), ([], 1609, 0), ([], 17, 0)⟩,
  ⟨22189, ([], 17, 0), ([2098609], 5, 1), ([], 1777, 0)⟩,
  ⟨22193, ([], 5, 1), ([], 17, 0), ([], 1217, 0)⟩,
  ⟨22229, ([], 409, 0), ([2680753], 139, 0), ([], 17, 0)⟩,
  ⟨22247, ([], 5, 1), ([122477361974861041], 19, 1), ([], 17, 0)⟩,
  ⟨22259, ([247731541, 123865771], 499, 0), ([], 281, 0), ([], 17, 0)⟩,
  ⟨22271, ([], 1861, 0), ([], 233, 0), ([6496946661089], 19, 1)⟩,
  ⟨22273, ([], 5, 1), ([], 673, 0), ([], 17, 0)⟩,
  ⟨22277, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨22279, ([], 233, 0), ([], 17, 0), ([30348382721190175279347846206832481], 7, 1)⟩,
  ⟨22283, ([], 5, 1), ([25266737], 3, 1), ([], 97, 0)⟩,
  ⟨22291, ([], 17, 2), ([123449180652959881], 7, 1), ([2689], 5, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered22100 : Covered censusCheck 22100 22300 :=
  packedSound censusCheck 22100 200 198213300047366411591754526436288646540040409463885797605913141541542700801614956858043216913927214775377166823556294977447165476147094484341045013664463035
    rows22100 (by decide +kernel)

private def rows22300 : List Row := [
  ⟨22303, ([], 5, 1), ([33721], 13, 0), ([], 113, 0)⟩,
  ⟨22307, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨22343, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨22349, ([], 241, 0), ([124739036845897801, 23660809], 5, 1), ([], 17, 0)⟩,
  ⟨22367, ([], 5, 1), ([8081], 3, 1), ([], 17, 0)⟩,
  ⟨22369, ([250186081], 37, 0), ([9473], 3, 1), ([], 17, 0)⟩,
  ⟨22381, ([], 13, 0), ([], 17, 0), ([], 1009, 0)⟩,
  ⟨22391, ([], 13, 0), ([], 17, 0), ([], 193, 0)⟩,
  ⟨22397, ([], 5, 1), ([], 17, 0), ([], 929, 0)⟩,
  ⟨22409, ([], 269, 0), ([280125697], 1663, 0), ([], 17, 0)⟩,
  ⟨22433, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨22441, ([9949], 5, 1), ([], 41, 0), ([378929], 3, 1)⟩,
  ⟨22447, ([], 5, 1), ([6181057], 13, 0), ([], 17, 0)⟩,
  ⟨22453, ([], 5, 1), ([33601], 53, 0), ([37409], 3, 1)⟩,
  ⟨22469, ([], 13, 0), ([], 113, 0), ([], 17, 0)⟩,
  ⟨22481, ([], 1193, 0), ([12552233], 3, 1), ([], 17, 0)⟩,
  ⟨22483, ([], 5, 1), ([], 17, 0), ([8270535090449], 19, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered22300 : Covered censusCheck 22300 22500 :=
  packedSound censusCheck 22300 200 6078814445161549250631706189766306696966364380374639126862557440717848231578308652012020098566919031440184261528523389895138238208494605924128357909699598811
    rows22300 (by decide +kernel)

private def rows22500 : List Row := [
  ⟨22501, ([253147501], 73, 0), ([], 401, 0), ([], 17, 0)⟩,
  ⟨22511, ([], 13, 0), ([20521], 331, 0), ([], 17, 0)⟩,
  ⟨22531, ([], 797, 0), ([], 113, 0), ([], 17, 0)⟩,
  ⟨22541, ([], 41, 0), ([], 313, 0), ([182129], 3, 1)⟩,
  ⟨22543, ([], 5, 1), ([129126936748274401], 7, 1), ([], 241, 0)⟩,
  ⟨22549, ([], 229, 0), ([], 1129, 0), ([], 17, 0)⟩,
  ⟨22567, ([], 5, 1), ([], 17, 0), ([132804337], 19, 1)⟩,
  ⟨22571, ([4337], 3, 1), ([137114137], 7, 1), ([], 17, 0)⟩,
  ⟨22573, ([], 5, 1), ([2129], 3, 1), ([], 17, 0)⟩,
  ⟨22613, ([], 5, 1), ([], 233, 0), ([], 17, 0)⟩,
  ⟨22619, ([255809581], 7, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨22621, ([], 317, 0), ([130923378346174441], 7, 1), ([], 17, 0)⟩,
  ⟨22637, ([], 5, 1), ([9601, 4801], 7, 1), ([], 17, 0)⟩,
  ⟨22639, ([], 109, 0), ([226201], 17, 0), ([], 17, 0)⟩,
  ⟨22643, ([], 5, 1), ([], 89, 0), ([], 1217, 0)⟩,
  ⟨22651, ([], 13, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨22669, ([], 197, 0), ([], 17, 0), ([3851041], 13, 0)⟩,
  ⟨22679, ([257168521], 13, 0), ([132271295872317841], 151, 0), ([], 449, 0)⟩,
  ⟨22691, ([], 17, 0), ([], 641, 0), ([171793], 7, 1)⟩,
  ⟨22697, ([], 5, 1), ([], 17, 2), ([32257], 127, 2)⟩,
  ⟨22699, ([], 17, 0), ([12409], 5, 1), ([], 433, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered22500 : Covered censusCheck 22500 22700 :=
  packedSound censusCheck 22500 200 144596487515992729262343145418081441862850349421322702876189250042144690914092518884428194339160493360339520572907460509881742426682974838124158268658019
    rows22500 (by decide +kernel)

private def rows22700 : List Row := [
  ⟨22709, ([], 1613, 0), ([21433], 7, 1), ([], 17, 0)⟩,
  ⟨22717, ([], 5, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨22721, ([258121921], 67, 0), ([], 17, 2), ([], 673, 0)⟩,
  ⟨22727, ([], 5, 1), ([], 17, 0), ([2417], 3, 1)⟩,
  ⟨22739, ([6637, 3319], 5, 1), ([133676618486509321], 7, 1), ([], 17, 0)⟩,
  ⟨22741, ([], 457, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨22751, ([], 1453, 0), ([671753], 3, 1), ([], 17, 0)⟩,
  ⟨22769, ([259213681], 7, 1), ([], 41, 0), ([], 17, 0)⟩,
  ⟨22777, ([], 5, 1), ([], 449, 0), ([], 17, 0)⟩,
  ⟨22783, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨22787, ([], 5, 1), ([134808915106711081], 193, 0), ([], 17, 0)⟩,
  ⟨22807, ([], 5, 1), ([], 449, 0), ([], 17, 0)⟩,
  ⟨22811, ([], 29, 0), ([2003201], 3, 1), ([], 17, 0)⟩,
  ⟨22817, ([], 5, 1), ([], 193, 0), ([], 17, 0)⟩,
  ⟨22853, ([], 5, 1), ([4409], 3, 1), ([], 17, 0)⟩,
  ⟨22859, ([], 13, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨22861, ([], 17, 0), ([], 89, 0), ([], 113, 0)⟩,
  ⟨22871, ([261541321], 7, 1), ([], 73, 0), ([], 17, 2)⟩,
  ⟨22877, ([], 5, 1), ([], 257, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered22700 : Covered censusCheck 22700 22900 :=
  packedSound censusCheck 22700 200 193385672747187129382230156457289348791218545818503717924393928400098554056763701025622898999420759625520047762632395698605227399020208157630056102268861199
    rows22700 (by decide +kernel)

private def rows22900 : List Row := [
  ⟨22901, ([], 13, 0), ([], 17, 0), ([1001653675889], 3, 1)⟩,
  ⟨22907, ([], 5, 1), ([], 17, 0), ([80369], 19, 1)⟩,
  ⟨22921, ([12409], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨22937, ([], 5, 1), ([], 257, 0), ([38305657481146662559107150940769761], 7, 1)⟩,
  ⟨22943, ([], 5, 1), ([12697], 7, 1), ([], 17, 0)⟩,
  ⟨22961, ([263603761], 37, 0), ([138973885099482721, 2662399], 5, 1), ([], 17, 0)⟩,
  ⟨22963, ([], 5, 1), ([], 41, 0), ([33932451766033], 587, 0)⟩,
  ⟨22973, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨22993, ([], 5, 1), ([], 17, 0), ([], 1153, 0)⟩,
  ⟨23003, ([], 5, 1), ([], 17, 0), ([], 1009, 0)⟩,
  ⟨23011, ([], 97, 0), ([], 617, 0), ([], 17, 0)⟩,
  ⟨23017, ([], 5, 1), ([], 73, 0), ([], 113, 0)⟩,
  ⟨23021, ([3449], 3, 1), ([], 449, 0), ([], 17, 0)⟩,
  ⟨23027, ([], 5, 1), ([], 17, 0), ([2801], 3, 1)⟩,
  ⟨23029, ([], 661, 0), ([], 1193, 0), ([], 17, 0)⟩,
  ⟨23039, ([], 17, 0), ([], 41, 0), ([315281], 3, 1)⟩,
  ⟨23041, ([], 13, 0), ([], 1481, 0), ([], 17, 0)⟩,
  ⟨23053, ([], 5, 1), ([], 97, 0), ([], 577, 0)⟩,
  ⟨23057, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨23059, ([2689], 5, 1), ([2552833], 67, 0), ([], 17, 0)⟩,
  ⟨23063, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨23071, ([266135521], 181, 0), ([], 17, 0), ([4124801], 3, 1)⟩,
  ⟨23081, ([], 1033, 0), ([18484889], 3, 1), ([], 17, 0)⟩,
  ⟨23087, ([], 5, 1), ([3445529], 3, 1), ([], 113, 0)⟩,
  ⟨23099, ([], 17, 0), ([1789993, 894997], 13, 0), ([40524291923042483760433712022447601, 49374313], 11, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered22900 : Covered censusCheck 22900 23100 :=
  packedSound censusCheck 22900 200 5099678508918035488923415172006759107642949244174118591634579941057382589227709211736236452514868926344526072023275601919169414125099836797073598320414184
    rows22900 (by decide +kernel)

private def rows23100 : List Row := [
  ⟨23117, ([], 5, 1), ([], 193, 0), ([], 17, 0)⟩,
  ⟨23131, ([], 37, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨23143, ([], 5, 1), ([], 137, 0), ([], 17, 0)⟩,
  ⟨23159, ([], 29, 0), ([927961], 7, 1), ([], 17, 0)⟩,
  ⟨23167, ([], 5, 1), ([], 313, 0), ([2098897], 239, 0)⟩,
  ⟨23173, ([], 5, 1), ([], 17, 0), ([2833], 13, 0)⟩,
  ⟨23189, ([5701, 2851], 23, 0), ([6473], 3, 1), ([], 1297, 0)⟩,
  ⟨23197, ([], 5, 1), ([], 17, 0), ([41920319524257698389614578002489681], 31, 2)⟩,
  ⟨23201, ([], 17, 0), ([331889], 3, 1), ([], 97, 0)⟩,
  ⟨23203, ([], 5, 1), ([], 17, 0), ([2833], 13, 0)⟩,
  ⟨23209, ([], 17, 0), ([], 41, 0), ([], 593, 0)⟩,
  ⟨23227, ([], 5, 1), ([31601], 3, 1), ([], 17, 0)⟩,
  ⟨23251, ([], 229, 0), ([], 1361, 0), ([], 17, 2)⟩,
  ⟨23269, ([], 17, 0), ([146582080920071161], 37, 0), ([], 1009, 0)⟩,
  ⟨23279, ([], 37, 0), ([785857, 392929], 5, 1), ([], 17, 0)⟩,
  ⟨23291, ([], 13, 0), ([], 41, 0), ([], 2017, 0)⟩,
  ⟨23293, ([], 5, 1), ([141497], 3, 1), ([], 17, 0)⟩,
  ⟨23297, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered23100 : Covered censusCheck 23100 23300 :=
  packedSound censusCheck 23100 200 1429224074469715021848570113019419536705892575728752381770027238702573855295848295172145895797486083672008893198661160953945473897341569342938679231352998831
    rows23100 (by decide +kernel)

private def rows23300 : List Row := [
  ⟨23311, ([], 17, 0), ([11617], 37, 0), ([15569], 3, 1)⟩,
  ⟨23321, ([], 101, 0), ([6977], 3, 1), ([], 17, 0)⟩,
  ⟨23327, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨23333, ([], 5, 1), ([], 17, 0), ([], 241, 0)⟩,
  ⟨23339, ([272354461], 1657, 0), ([], 17, 0), ([41809], 5, 1)⟩,
  ⟨23357, ([], 5, 1), ([], 1697, 0), ([44290082600982554235217716430683601], 19, 1)⟩,
  ⟨23369, ([], 13, 0), ([], 241, 0), ([], 17, 2)⟩,
  ⟨23371, ([], 17, 2), ([8969], 3, 1), ([44502905660796159332227777267324081], 7, 1)⟩,
  ⟨23399, ([], 97, 0), ([], 641, 0), ([], 17, 0)⟩,
  ⟨23417, ([], 5, 1), ([], 17, 0), ([], 193, 0)⟩,
  ⟨23431, ([], 13, 0), ([150706956858160561], 199, 0), ([], 17, 0)⟩,
  ⟨23447, ([], 5, 1), ([151119023317476241], 7, 1), ([], 97, 0)⟩,
  ⟨23459, ([2729], 3, 1), ([], 89, 0), ([45861258307015134724157737009300561], 19, 1)⟩,
  ⟨23473, ([], 5, 1), ([2273], 3, 1), ([], 1153, 0)⟩,
  ⟨23497, ([], 5, 1), ([3361], 41, 2), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered23300 : Covered censusCheck 23300 23500 :=
  packedSound censusCheck 23300 200 178901732070939281403665916559765324606730569788320901382287968317942548465811192001401543498531375452785680287879818892445797392596723005761582580584922254
    rows23300 (by decide +kernel)

private def rows23500 : List Row := [
  ⟨23509, ([], 13, 0), ([], 17, 0), ([14303281], 7, 1)⟩,
  ⟨23531, ([], 29, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨23537, ([], 5, 1), ([], 17, 0), ([879735377], 19, 1)⟩,
  ⟨23539, ([277042261], 7, 1), ([], 1049, 0), ([], 17, 0)⟩,
  ⟨23549, ([], 17, 0), ([37409], 3, 1), ([], 193, 0)⟩,
  ⟨23557, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨23561, ([], 13, 2), ([], 41, 0), ([23057], 3, 1)⟩,
  ⟨23563, ([], 5, 1), ([42929], 3, 1), ([], 97, 0)⟩,
  ⟨23567, ([], 5, 1), ([154236517796686561], 157, 0), ([], 17, 2)⟩,
  ⟨23581, ([29537], 3, 1), ([], 17, 0), ([4657], 17, 0)⟩,
  ⟨23593, ([], 5, 1), ([154918283072931601], 7, 1), ([], 17, 0)⟩,
  ⟨23599, ([], 1489, 0), ([], 113, 0), ([], 17, 0)⟩,
  ⟨23603, ([], 5, 1), ([155181101375194441], 163, 0), ([], 17, 0)⟩,
  ⟨23609, ([], 17, 0), ([57182929], 5, 1), ([68876574388029697], 733, 0)⟩,
  ⟨23623, ([], 5, 1), ([9473], 3, 1), ([], 17, 2)⟩,
  ⟨23627, ([], 5, 1), ([155813229624823321], 43, 0), ([], 17, 0)⟩,
  ⟨23629, ([], 13, 0), ([4049], 3, 1), ([], 401, 0)⟩,
  ⟨23633, ([], 5, 1), ([19006409], 3, 1), ([], 17, 2)⟩,
  ⟨23663, ([], 5, 1), ([], 313, 0), ([2436257], 3, 1)⟩,
  ⟨23669, ([], 677, 0), ([], 233, 0), ([], 17, 0)⟩,
  ⟨23671, ([], 1117, 0), ([], 41, 0), ([], 17, 0)⟩,
  ⟨23677, ([], 5, 1), ([], 1201, 0), ([], 641, 0)⟩,
  ⟨23687, ([], 5, 1), ([36452201], 3, 1), ([], 17, 0)⟩,
  ⟨23689, ([], 41, 0), ([], 17, 0), ([], 193, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered23500 : Covered censusCheck 23500 23700 :=
  packedSound censusCheck 23500 200 898297265290751081741761478436669333189174059636880500628687325228840097504744658270256615483166585770007897977189717455017280511001048630544312021681377297
    rows23500 (by decide +kernel)

private def rows23700 : List Row := [
  ⟨23719, ([], 17, 0), ([158254294699451761], 7, 1), ([], 881, 0)⟩,
  ⟨23741, ([2381], 3, 1), ([], 17, 0), ([50461722210467318621022835192593361, 56509], 5, 1)⟩,
  ⟨23743, ([], 5, 1), ([51001], 7, 1), ([], 17, 0)⟩,
  ⟨23747, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨23753, ([], 5, 1), ([], 41, 0), ([], 97, 0)⟩,
  ⟨23761, ([5581, 2791], 349, 0), ([3889], 5, 1), ([], 17, 0)⟩,
  ⟨23767, ([], 5, 1), ([], 353, 0), ([707861009], 3, 1)⟩,
  ⟨23773, ([], 5, 1), ([4793], 3, 1), ([], 17, 2)⟩,
  ⟨23789, ([], 41, 0), ([2857], 1429, 0), ([], 17, 0)⟩,
  ⟨23801, ([], 61, 0), ([160454101043367601, 80227050521683801], 11, 0), ([], 113, 0)⟩,
  ⟨23813, ([], 5, 1), ([160777937161671481], 691, 0), ([51978353026410593], 3, 1)⟩,
  ⟨23819, ([], 1433, 0), ([], 17, 0), ([24585534687761], 3, 1)⟩,
  ⟨23827, ([], 5, 1), ([161156365229456521], 61, 0), ([], 17, 0)⟩,
  ⟨23831, ([283958281, 2917], 1459, 0), ([161264610129033361], 7, 1), ([], 17, 0)⟩,
  ⟨23833, ([], 5, 1), ([5273], 3, 1), ([7806289], 5, 1)⟩,
  ⟨23857, ([], 5, 1), ([134081], 3, 1), ([], 17, 0)⟩,
  ⟨23869, ([], 617, 0), ([115932721, 2719], 5, 1), ([], 257, 0)⟩,
  ⟨23873, ([], 5, 1), ([391801], 227, 0), ([], 17, 0)⟩,
  ⟨23879, ([], 29, 0), ([], 137, 0), ([], 17, 0)⟩,
  ⟨23887, ([], 5, 1), ([], 17, 0), ([], 337, 0)⟩,
  ⟨23893, ([], 5, 1), ([], 17, 0), ([], 257, 0)⟩,
  ⟨23899, ([], 13, 2), ([86137], 13, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered23700 : Covered censusCheck 23700 23900 :=
  packedSound censusCheck 23700 200 38754926458525880428832865369484245499528556140752552278456938227015468205950228128122231280170393781924306022383723567938790506040326904837642634389762464
    rows23700 (by decide +kernel)

private def rows23900 : List Row := [
  ⟨23909, ([285820141, 142910071], 149, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨23911, ([], 181, 0), ([], 17, 0), ([297169], 5, 1)⟩,
  ⟨23917, ([], 5, 1), ([], 17, 0), ([53533252760529959822828802727877521], 7, 1)⟩,
  ⟨23929, ([286298521, 6367], 199, 0), ([], 89, 0), ([], 17, 0)⟩,
  ⟨23957, ([], 5, 1), ([164702327257373401], 19, 1), ([], 337, 0)⟩,
  ⟨23971, ([], 29, 0), ([], 41, 0), ([], 97, 0)⟩,
  ⟨23977, ([], 5, 1), ([165253009528123921, 82626504764061961], 11, 0), ([], 17, 0)⟩,
  ⟨23981, ([], 97, 0), ([], 601, 0), ([], 17, 0)⟩,
  ⟨23993, ([], 5, 1), ([], 89, 0), ([], 17, 0)⟩,
  ⟨24001, ([288024001], 19, 1), ([165915649728048001, 2344780621], 337, 0), ([], 17, 0)⟩,
  ⟨24007, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨24019, ([], 13, 0), ([], 17, 0), ([], 673, 0)⟩,
  ⟨24023, ([], 5, 1), ([], 17, 0), ([8185970321], 3, 1)⟩,
  ⟨24029, ([], 13, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨24043, ([], 5, 1), ([45857129], 3, 1), ([], 17, 0)⟩,
  ⟨24049, ([], 157, 0), ([167246906578034401], 7, 1), ([], 17, 0)⟩,
  ⟨24061, ([2621], 3, 1), ([393577], 47, 0), ([], 17, 0)⟩,
  ⟨24071, ([], 13, 0), ([], 137, 0), ([11206325173457], 3, 1)⟩,
  ⟨24077, ([], 5, 1), ([], 281, 0), ([], 17, 0)⟩,
  ⟨24083, ([], 5, 1), ([260580769], 5, 1), ([], 17, 0)⟩,
  ⟨24091, ([290188141], 127, 0), ([], 17, 0), ([362836003386881], 3, 1)⟩,
  ⟨24097, ([], 5, 1), ([], 17, 2), ([], 433, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered23900 : Covered censusCheck 23900 24100 :=
  packedSound censusCheck 23900 200 178901211699117210660611465026953519473977447263389900580650135401290694065809881056473079905604805667904014888323260767611880335808224216278865269929142539
    rows23900 (by decide +kernel)

private def rows24100 : List Row := [
  ⟨24103, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨24107, ([], 5, 1), ([], 89, 0), ([3041], 3, 1)⟩,
  ⟨24109, ([10993], 23, 0), ([1256737], 7, 1), ([], 17, 0)⟩,
  ⟨24113, ([], 5, 1), ([], 113, 0), ([], 17, 0)⟩,
  ⟨24121, ([290911321], 13, 0), ([], 17, 2), ([], 1361, 0)⟩,
  ⟨24133, ([], 5, 1), ([169595863675026361], 7, 1), ([], 17, 0)⟩,
  ⟨24137, ([], 5, 1), ([169708332433081681], 37, 0), ([], 17, 0)⟩,
  ⟨24151, ([291635401, 145817701, 72908851], 19, 1), ([5521], 11, 0), ([], 17, 0)⟩,
  ⟨24169, ([], 29, 0), ([], 433, 0), ([], 17, 0)⟩,
  ⟨24179, ([], 449, 0), ([], 337, 0), ([], 17, 0)⟩,
  ⟨24181, ([], 41, 0), ([170949184172209561], 7, 1), ([], 17, 0)⟩,
  ⟨24197, ([], 5, 1), ([], 409, 0), ([], 17, 0)⟩,
  ⟨24203, ([], 5, 1), ([], 97, 0), ([], 17, 0)⟩,
  ⟨24223, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨24229, ([], 17, 0), ([2161], 23, 0), ([3169], 5, 1)⟩,
  ⟨24239, ([], 1637, 0), ([], 137, 0), ([], 17, 0)⟩,
  ⟨24247, ([], 5, 1), ([704441], 3, 1), ([], 17, 0)⟩,
  ⟨24251, ([], 53, 0), ([], 17, 0), ([59814601994953135972367408139222001], 373, 0)⟩,
  ⟨24281, ([], 41, 0), ([], 521, 0), ([], 17, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered24100 : Covered censusCheck 24100 24300 :=
  packedSound censusCheck 24100 200 719657112460074859829528115275719548115305208757857070485453238959516356176081625391782868447342167423604002745323759525300952036359274843220998346402073480
    rows24100 (by decide +kernel)

private def rows24300 : List Row := [
  ⟨24317, ([], 5, 1), ([174827595081643561, 1840723, 460181], 3, 1), ([], 17, 0)⟩,
  ⟨24329, ([295950121], 13, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨24337, ([], 5, 1), ([175403466773102881], 19, 1), ([], 17, 0)⟩,
  ⟨24359, ([296680441], 379, 0), ([], 17, 0), ([], 97, 0)⟩,
  ⟨24371, ([296972821, 148486411, 37121603], 3, 1), ([], 241, 0), ([], 17, 0)⟩,
  ⟨24373, ([], 5, 1), ([1097081], 3, 1), ([], 17, 0)⟩,
  ⟨24379, ([10861, 5431], 7, 1), ([176617427081440441], 19, 1), ([62387431097735862232691464697668081], 7, 1)⟩,
  ⟨24391, ([], 17, 0), ([], 457, 0), ([505409], 3, 1)⟩,
  ⟨24407, ([], 5, 1), ([177430227310659601], 37, 0), ([], 17, 2)⟩,
  ⟨24413, ([], 5, 1), ([177604763138747881], 19, 1), ([], 257, 0)⟩,
  ⟨24419, ([], 13, 0), ([], 257, 0), ([], 17, 0)⟩,
  ⟨24421, ([298192621], 7, 1), ([], 17, 0), ([14808097, 2459], 3, 1)⟩,
  ⟨24439, ([], 313, 0), ([], 41, 2), ([], 17, 0)⟩,
  ⟨24443, ([], 5, 1), ([452377, 226189], 5, 1), ([], 17, 0)⟩,
  ⟨24469, ([299365981], 1867, 0), ([87313], 149, 0), ([], 17, 0)⟩,
  ⟨24473, ([], 5, 1), ([], 353, 0), ([], 17, 0)⟩,
  ⟨24481, ([], 401, 0), ([4273, 2137], 1069, 0), ([], 113, 2)⟩,
  ⟨24499, ([300100501], 13, 0), ([], 17, 0), ([50844529251794881, 25422264625897441], 61, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered24300 : Covered censusCheck 24300 24500 :=
  packedSound censusCheck 24300 200 19453813254450925678978935065761874399872002670880943025635455223207352981107537683581130647621789777526952015578491316942877697522336161953718609263258340
    rows24300 (by decide +kernel)

private def rows24500 : List Row := [
  ⟨24509, ([], 41, 0), ([], 409, 0), ([], 17, 0)⟩,
  ⟨24517, ([], 5, 1), ([2254297, 1127149], 5, 1), ([], 17, 0)⟩,
  ⟨24527, ([], 5, 1), ([], 89, 0), ([17713], 17, 0)⟩,
  ⟨24533, ([], 5, 1), ([], 17, 0), ([], 97, 0)⟩,
  ⟨24547, ([], 5, 1), ([176329], 5, 1), ([38273], 3, 1)⟩,
  ⟨24551, ([], 29, 0), ([432857], 3, 1), ([], 17, 0)⟩,
  ⟨24571, ([301867021], 19, 1), ([], 409, 0), ([], 17, 0)⟩,
  ⟨24593, ([], 5, 1), ([182900984637645601, 91450492318822801], 11, 0), ([], 17, 0)⟩,
  ⟨24611, ([], 37, 0), ([], 73, 0), ([], 17, 0)⟩,
  ⟨24623, ([], 5, 1), ([], 73, 0), ([], 17, 0)⟩,
  ⟨24631, ([303343081], 7, 1), ([], 17, 0), ([], 337, 0)⟩,
  ⟨24659, ([], 173, 0), ([], 17, 0), ([68355535387039683488878252142831761], 7, 1)⟩,
  ⟨24671, ([], 17, 0), ([], 97, 0), ([8353, 4177], 2089, 0)⟩,
  ⟨24677, ([], 5, 1), ([398273], 3, 1), ([], 17, 0)⟩,
  ⟨24683, ([], 5, 1), ([3121], 7, 1), ([30494881], 11, 0)⟩,
  ⟨24691, ([], 29, 0), ([], 1193, 0), ([], 17, 0)⟩,
  ⟨24697, ([], 5, 1), ([], 1777, 0), ([], 241, 0)⟩
]

set_option maxRecDepth 4096 in
private theorem covered24500 : Covered censusCheck 24500 24700 :=
  packedSound censusCheck 24500 200 178901206546925133573242117552469590661687037531181584675195458366032801958593953932236434996936941379595703096245644774163448634362980844158932194687879600
    rows24500 (by decide +kernel)

private def rows24700 : List Row := [
  ⟨24709, ([305267341], 97, 0), ([], 17, 0), ([1294609], 5, 1)⟩,
  ⟨24733, ([], 5, 1), ([], 17, 0), ([2113], 7, 1)⟩,
  ⟨24749, ([], 29, 0), ([77713], 7, 1), ([], 17, 0)⟩,
  ⟨24763, ([], 5, 1), ([188010902849828281], 7, 1), ([], 17, 0)⟩,
  ⟨24767, ([], 5, 1), ([], 17, 0), ([642129568656337], 7, 1)⟩,
  ⟨24781, ([], 53, 2), ([], 769, 0), ([], 17, 0)⟩,
  ⟨24793, ([], 5, 1), ([], 241, 0), ([], 17, 0)⟩,
  ⟨24799, ([], 13, 0), ([], 97, 0), ([741137], 3, 1)⟩,
  ⟨24809, ([], 13, 0), ([1698913], 7, 1), ([], 17, 0)⟩,
  ⟨24821, ([], 37, 0), ([79717177, 3343], 19, 1), ([72031788960748531493555039108456881], 463, 0)⟩,
  ⟨24841, ([], 17, 0), ([8377], 59, 0), ([21693361], 491, 0)⟩,
  ⟨24847, ([], 5, 1), ([], 593, 0), ([], 17, 0)⟩,
  ⟨24851, ([], 13, 0), ([190697711723992201], 37, 0), ([], 17, 0)⟩,
  ⟨24859, ([6421], 19, 1), ([], 1297, 0), ([], 17, 0)⟩,
  ⟨24877, ([], 5, 1), ([4086457], 59, 0), ([], 17, 0)⟩,
  ⟨24889, ([3121], 7, 1), ([15377], 3, 1), ([933649], 5, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered24700 : Covered censusCheck 24700 24900 :=
  packedSound censusCheck 24700 200 541013289947350705452010363637036282710407043912261439178029474377778834557660011099893561971244378586602688778220389779510787453916499314886249694660103871
    rows24700 (by decide +kernel)

private def rows24900 : List Row := [
  ⟨24907, ([], 5, 1), ([], 17, 0), ([1333136046337], 743, 0)⟩,
  ⟨24917, ([], 5, 1), ([192731638309379161], 7, 1), ([], 17, 0)⟩,
  ⟨24919, ([], 41, 0), ([], 233, 0), ([], 17, 2)⟩,
  ⟨24923, ([], 5, 1), ([192917344065926521], 7, 1), ([148588753, 4721], 3, 1)⟩,
  ⟨24943, ([], 5, 1), ([], 233, 0), ([48334849], 5, 1)⟩,
  ⟨24953, ([], 5, 1), ([], 1049, 0), ([], 17, 0)⟩,
  ⟨24967, ([], 5, 1), ([20161], 17, 0), ([], 17, 0)⟩,
  ⟨24971, ([], 137, 0), ([], 17, 0), ([10738518514049], 19, 1)⟩,
  ⟨24977, ([], 5, 1), ([194594741266789921], 373, 0), ([65393], 3, 1)⟩,
  ⟨24979, ([311975221], 13, 0), ([], 97, 0), ([], 17, 0)⟩,
  ⟨24989, ([3061], 1531, 0), ([194968976808457321], 1993, 0), ([3137], 3, 1)⟩
]

set_option maxRecDepth 4096 in
private theorem covered24900 : Covered censusCheck 24900 24990 :=
  packedSound censusCheck 24900 90 28605338883687603658616031912007298709001921553145776344985395767626
    rows24900 (by decide +kernel)

theorem coveredCensus : Covered (OMASeedPaths.check OMASeedPrimes.censusMarked) 2100 24990 :=
  join
    (join
      (join
        (join
          (join
            (join
              (covered2100)
              (join
                (covered2300)
                (covered2500)))
            (join
              (join
                (covered2700)
                (covered2900))
              (join
                (covered3100)
                (covered3300))))
          (join
            (join
              (covered3500)
              (join
                (covered3700)
                (covered3900)))
            (join
              (join
                (covered4100)
                (covered4300))
              (join
                (covered4500)
                (covered4700)))))
        (join
          (join
            (join
              (covered4900)
              (join
                (covered5100)
                (covered5300)))
            (join
              (join
                (covered5500)
                (covered5700))
              (join
                (covered5900)
                (covered6100))))
          (join
            (join
              (covered6300)
              (join
                (covered6500)
                (covered6700)))
            (join
              (join
                (covered6900)
                (covered7100))
              (join
                (covered7300)
                (covered7500))))))
      (join
        (join
          (join
            (join
              (covered7700)
              (join
                (covered7900)
                (covered8100)))
            (join
              (join
                (covered8300)
                (covered8500))
              (join
                (covered8700)
                (covered8900))))
          (join
            (join
              (covered9100)
              (join
                (covered9300)
                (covered9500)))
            (join
              (join
                (covered9700)
                (covered9900))
              (join
                (covered10100)
                (covered10300)))))
        (join
          (join
            (join
              (covered10500)
              (join
                (covered10700)
                (covered10900)))
            (join
              (join
                (covered11100)
                (covered11300))
              (join
                (covered11500)
                (covered11700))))
          (join
            (join
              (join
                (covered11900)
                (covered12100))
              (join
                (covered12300)
                (covered12500)))
            (join
              (join
                (covered12700)
                (covered12900))
              (join
                (covered13100)
                (covered13300)))))))
    (join
      (join
        (join
          (join
            (join
              (covered13500)
              (join
                (covered13700)
                (covered13900)))
            (join
              (join
                (covered14100)
                (covered14300))
              (join
                (covered14500)
                (covered14700))))
          (join
            (join
              (covered14900)
              (join
                (covered15100)
                (covered15300)))
            (join
              (join
                (covered15500)
                (covered15700))
              (join
                (covered15900)
                (covered16100)))))
        (join
          (join
            (join
              (covered16300)
              (join
                (covered16500)
                (covered16700)))
            (join
              (join
                (covered16900)
                (covered17100))
              (join
                (covered17300)
                (covered17500))))
          (join
            (join
              (join
                (covered17700)
                (covered17900))
              (join
                (covered18100)
                (covered18300)))
            (join
              (join
                (covered18500)
                (covered18700))
              (join
                (covered18900)
                (covered19100))))))
      (join
        (join
          (join
            (join
              (covered19300)
              (join
                (covered19500)
                (covered19700)))
            (join
              (join
                (covered19900)
                (covered20100))
              (join
                (covered20300)
                (covered20500))))
          (join
            (join
              (covered20700)
              (join
                (covered20900)
                (covered21100)))
            (join
              (join
                (covered21300)
                (covered21500))
              (join
                (covered21700)
                (covered21900)))))
        (join
          (join
            (join
              (covered22100)
              (join
                (covered22300)
                (covered22500)))
            (join
              (join
                (covered22700)
                (covered22900))
              (join
                (covered23100)
                (covered23300))))
          (join
            (join
              (join
                (covered23500)
                (covered23700))
              (join
                (covered23900)
                (covered24100)))
            (join
              (join
                (covered24300)
                (covered24500))
              (join
                (covered24700)
                (covered24900)))))))

end OMASeedCoverage

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2.H1 := by
  intro n w z t j model big divides residue allowed hit
  have prime := ((model.2.1 w).mpr (Or.inl rfl)).1
  have upper : w < 24990 := Nat.lt_succ_of_le model.2.2.2.1
  obtain ⟨record, verified⟩ :=
    OMASeedCoverage.coveredCensus w model.2.2.1 upper prime j allowed
  exact OMASeedPaths.check_sound model big divides residue hit OMASeedPrimes.censusPrime verified
