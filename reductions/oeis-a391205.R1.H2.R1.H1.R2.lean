import OMAReductions.R_oeis_a391205_R1_H2_R1

/-
# A391205. Decimal restrictions and the gaps of a least exception

Credit: @William7743 with OpenAI Codex.
Parent by @KeyJayY. We use the decimal membership lemma from @ellisjr's R1.
Source: https://oeis.org/A391205

Read the base from right to left. Each digit fixes a new decimal column
of all fourteen powers, regardless of the digits yet to be read. A small
state keeps track of which prefixes still satisfy a restriction. In the
alphabet test, extending a short number with zeros may add an extra symbol.
The test then checks the finished number separately. Splitting the work
by the residue of the six-digit suffix modulo 11 keeps each kernel check small.

The unconditional tests work for even m with a nonzero units digit and
m mod 1000000 different from 2. No upper bound on m is used. At a least
exception every proper suffix r of length j >= 6 hits only above that cut,
so the new hypotheses require a lower bound on r as well as a witness.
-/

namespace OMA.R_oeis_a391205_R1_H2_R1_H1_R2

open OMA.R_oeis_a391205_R1

theorem column {x y i k : ℕ} (h : x ≡ y [MOD 10^i * 10]) :
    x^k / 10^i % 10 = y^k / 10^i % 10 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (y^k)]
  exact congrArg (· / 10^i) (h.pow k)

theorem scan {σ : Type} (m depth : ℕ) (s : σ) (push : σ → ℕ → σ)
    (ok : σ → Bool) (pad : Bool) (P : ℕ → σ → Prop)
    (ten : m % 10 ≠ 0) (even : m % 2 = 0) (short : m % 1000000 ≠ 2)
    (parts bucket : ℕ) (slice : m % 1000000 % parts = bucket)
    (init : P 1 s)
    (step : ∀ (q : ℕ) (a : σ), 0 < q → P q a →
      let b := push a (m / q % 10)
      P (q * 10) b ∧ (ok b = true ∨ (pad = true ∧ m < q))) :
    let go := fun (_ : Unit) (next : ℕ → ℕ → σ → Bool) (q r : ℕ) (a : σ) =>
      (List.range 10).all fun d =>
        let x := r + q * d
        let b := push a d
        (q == 1 && (d == 0 || d % 2 == 1)) ||
        (q == 100000 && (x == 2 || x % parts != bucket)) ||
        (if ok b then
          (List.range 14).any (fun k => x^(k+1) / q % 10 == 7) ||
          next (q*10) x b
        else
          !pad || !(d == 0) || (r == 2) ||
          (List.range 14).any fun k =>
            (List.range depth).any fun j => r^(k+1) / 10^j % 10 == 7)
    (List.replicate depth ()).foldr go (fun _ _ _ => false) 1 0 s = true →
      ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ i < depth ∧ m^k / 10^i % 10 = 7 := by
  intro go
  suffices ∀ n i r a, n+i = depth → m % 10^i = r → P (10^i) a →
      (List.replicate n ()).foldr go (fun _ _ _ => false) (10^i) r a = true →
      ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ i < depth ∧ m^k / 10^i % 10 = 7 from
    this depth 0 0 s rfl (by rw [pow_zero, Nat.mod_one]) init
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro i r a len base inv tree
    let q := 10^i
    let d := m / q % 10
    let x := r + q*d
    have upd : m % (q*10) = x := by
      rw [Nat.mod_mul, show m % q = r from base]
    have hd : d < 10 := Nat.mod_lt _ (by decide)
    have start : (q == 1 && (d == 0 || d % 2 == 1)) = false := by
      by_cases u : q = 1
      · have : d = m % 10 := by simp [d,u]
        have : d ≠ 0 ∧ d % 2 ≠ 1 := by omega
        simp [this.1,this.2]
      · simp [u]
    have cut : (q == 100000 && (x == 2 || x % parts != bucket)) = false := by
      by_cases u : q = 100000
      · have : x ≠ 2 := by rw [← upd, u]; exact short
        have same : x % parts = bucket := by rw [← upd,u]; exact slice
        simp [this,same]
      · simp [u]
    rw [List.replicate_succ, List.foldr_cons] at tree
    have hit := List.all_eq_true.mp tree d (List.mem_range.mpr hd)
    let b := push a d
    change ((_ || _) ||
      (if ok b then
        (List.range 14).any (fun k => x^(k+1) / q % 10 == 7) ||
        (List.replicate n ()).foldr go (fun _ _ _ => false) (q*10) x b
      else
        !pad || !(d == 0) || (r == 2) ||
        (List.range 14).any fun k =>
          (List.range depth).any fun j => r^(k+1) / 10^j % 10 == 7)) = true at hit
    obtain ⟨keep,valid⟩ := step q a (by unfold q; positivity) inv
    rcases Bool.or_eq_true_iff.mp hit with bad | rest
    · change ((_ : Bool) || (_ : Bool)) = true at bad
      exact False.elim (by
        have e := congrArg₂ (· || ·) start cut
        exact Bool.false_ne_true (e.symm.trans bad))
    by_cases yes : ok b = true
    · rw [if_pos yes] at rest
      rcases Bool.or_eq_true_iff.mp rest with found | more
      · obtain ⟨k,hk,digit⟩ := List.any_eq_true.mp found
        have hm : m ≡ x [MOD 10^i * 10] := by
          change m % (q*10) = x % (q*10)
          rw [← upd, Nat.mod_mod]
        exact ⟨k+1,i,by omega,List.mem_range.mp hk,by omega,(column hm).trans (eq_of_beq digit)⟩
      · apply ih (i+1) x b (by omega) <;> rw [pow_succ]
        · exact upd
        · exact keep
        · exact more
    · rw [if_neg yes] at rest
      obtain ⟨hp,small⟩ := valid.resolve_left yes
      have dzero : d = 0 := by simp [d,Nat.div_eq_of_lt small]
      have rfl' : r = m := base.symm.trans (Nat.mod_eq_of_lt small)
      have rne : r ≠ 2 := fun h => short (by rw [← rfl',h])
      have nr : (r == 2) = false := by simp [rne]
      simp only [hp,dzero,beq_self_eq_true,Bool.not_true,Bool.false_or,nr] at rest
      obtain ⟨k,hk,g⟩ := List.any_eq_true.mp rest
      obtain ⟨j,hj,f⟩ := List.any_eq_true.mp g
      rw [rfl'] at f
      exact ⟨k+1,j,by omega,List.mem_range.mp hk,List.mem_range.mp hj,eq_of_beq f⟩

theorem pay (m cap : ℕ) (cost : ℕ → ℕ) (zero : cost 0 = 0) :
    ∀ (q a : ℕ), 0 < q →
    a + ((Nat.digits 10 (m/q)).map cost).sum ≤ cap →
    let b := a + cost (m / q % 10)
    b + ((Nat.digits 10 (m / (q * 10))).map cost).sum ≤ cap ∧
    (decide (b ≤ cap) = true ∨ (false = true ∧ m < q)) := by
  intro q a _ h
  dsimp only
  rw [← Nat.div_div_eq_div_mul]
  by_cases hz : m / q = 0
  · simp [hz,zero] at h ⊢
    exact h
  rw [Nat.digits_eq_cons_digits_div (by decide) hz] at h
  simp only [List.map_cons,List.sum_cons,← Nat.add_assoc] at h
  exact ⟨h,Or.inl (decide_eq_true (by omega))⟩

set_option maxHeartbeats 48000000 in
/-- A base of arbitrary length with at most six nonzero digits. -/
theorem sparse (m : ℕ) (ten : m % 10 ≠ 0) (even : m % 2 = 0)
    (short : m % 1000000 ≠ 2)
    (bound : ((Nat.digits 10 m).map (fun d => if d = 0 then 0 else 1)).sum ≤ 6) :
    ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ i < 25 ∧ m^k / 10^i % 10 = 7 := by
  refine scan m 25 0 (fun a d => a + (if d = 0 then 0 else 1))
    (fun a => decide (a ≤ 6)) false
    (fun q a => a + ((Nat.digits 10 (m/q)).map (fun d => if d = 0 then 0 else 1)).sum ≤ 6)
    ten even short 11 (m % 1000000 % 11) rfl ?_ (pay m 6 (fun d => if d = 0 then 0 else 1) rfl) ?_
  · simpa using bound
  · have lt : m % 1000000 % 11 < 11 := Nat.mod_lt _ (by decide)
    generalize m % 1000000 % 11 = a at lt ⊢
    interval_cases a <;> decide +kernel

set_option maxHeartbeats 48000000 in
/-- A base of arbitrary length with digit sum at most twenty. -/
theorem light (m : ℕ) (ten : m % 10 ≠ 0) (even : m % 2 = 0)
    (short : m % 1000000 ≠ 2)
    (bound : (Nat.digits 10 m).sum ≤ 20) :
    ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ i < 29 ∧ m^k / 10^i % 10 = 7 := by
  refine scan m 29 0 (fun a d => a + d)
    (fun a => decide (a ≤ 20)) false
    (fun q a => a + ((Nat.digits 10 (m/q)).map id).sum ≤ 20)
    ten even short 11 (m % 1000000 % 11) rfl ?_ (pay m 20 id rfl) ?_
  · simpa using bound
  · have lt : m % 1000000 % 11 < 11 := Nat.mod_lt _ (by decide)
    generalize m % 1000000 % 11 = a at lt ⊢
    interval_cases a <;> decide +kernel

set_option maxHeartbeats 25000000 in
/-- Digits read as leading padding count only inside the test. -/
theorem inventory (m : ℕ) (z : Bool) (ten : m % 10 ≠ 0) (even : m % 2 = 0)
    (short : m % 1000000 ≠ 2) (few : (Nat.digits 10 m).toFinset.card ≤ if z then 3 else 4)
    (nz : z = true ∨ 0 ∉ Nat.digits 10 m) :
    ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ i < (if z then 29 else 41) ∧ m^k / 10^i % 10 = 7 := by
  refine scan m (if z then 29 else 41) ([] : List ℕ) (fun s d => if d ∈ s then s else d :: s)
    (fun s => decide (s.length ≤ (if z then 3 else 4) ∧ (z = true ∨ 0 ∉ s))) true
    (fun q s => s.Nodup ∧ (∀ d ∈ s, d ∈ Nat.digits 10 m ∨ m < q) ∧
      Nat.digits 10 (m/q) ⊆ Nat.digits 10 m)
    ten even short 1 0 (Nat.mod_one _) ?_ ?_ ?_
  · simp
  · intro q s pos inv
    obtain ⟨nd,hsub,rest⟩ := inv
    let d := m / q % 10
    let t := if d ∈ s then s else d :: s
    have nodup : t.Nodup := by
      unfold t
      split
      · exact nd
      · exact nd.cons (by assumption)
    have below : ∀ e ∈ t, e ∈ Nat.digits 10 m ∨ m < q := by
      intro e he
      by_cases small : m < q
      · exact Or.inr small
      have nz : m / q ≠ 0 := (Nat.div_pos (by omega) pos).ne'
      rw [Nat.digits_eq_cons_digits_div (by decide) nz] at rest
      have sub : e ∈ d :: s := by
        unfold t at he
        split at he
        · exact List.mem_cons_of_mem _ he
        · exact he
      rcases List.mem_cons.mp sub with rfl | h
      · exact Or.inl (rest (by simp [d]))
      · exact hsub _ h
    refine ⟨⟨nodup,fun e he => (below e he).imp_right (by omega),?_⟩,?_⟩
    · rw [← Nat.div_div_eq_div_mul]
      by_cases z : m / q = 0
      · simp [z]
      rw [Nat.digits_eq_cons_digits_div (by decide) z] at rest
      exact fun _ he => rest (List.mem_cons_of_mem _ he)
    · by_cases small : m < q
      · exact Or.inr ⟨rfl,small⟩
      have sub : t.toFinset ⊆ (Nat.digits 10 m).toFinset := by
        intro e he
        exact List.mem_toFinset.mpr ((below e (List.mem_toFinset.mp he)).resolve_right small)
      have card := (Finset.card_le_card sub).trans few
      rw [List.toFinset_card_of_nodup nodup] at card
      have ht : z = true ∨ 0 ∉ t := nz.imp_right fun h mem => h ((below _ mem).resolve_right small)
      exact Or.inl (decide_eq_true ⟨card,ht⟩)
  · cases z <;> decide +kernel

set_option maxHeartbeats 1800000 in
/-- Each window is best possible for its own class. The middle base
simultaneously witnesses sharpness for digit sum and alphabet size. -/
theorem window_limits :
    let a := 80000000390000100500002
    let b := 12000202011100101002002
    let c := 2299329292893982293293922833233228939222
    (∀ m ∈ [a,b,c], m % 10 ≠ 0 ∧ m % 2 = 0 ∧ m % 1000000 ≠ 2) ∧
    ((Nat.digits 10 a).map (fun d => if d = 0 then 0 else 1)).sum = 6 ∧
    (Nat.digits 10 b).sum ≤ 20 ∧ (Nat.digits 10 b).toFinset.card = 3 ∧
    (Nat.digits 10 c).toFinset.card = 4 ∧ 0 ∉ Nat.digits 10 c ∧
    (∀ k : Fin 14, ∀ i : Fin 24, a^(k.val+1) / 10^i.val % 10 ≠ 7) ∧
    (∀ k : Fin 14, ∀ i : Fin 28, b^(k.val+1) / 10^i.val % 10 ≠ 7) ∧
    (∀ k : Fin 14, ∀ i : Fin 40, c^(k.val+1) / 10^i.val % 10 ≠ 7) ∧
    a^14 / 10^24 % 10 = 7 ∧ b^7 / 10^28 % 10 = 7 ∧ c^10 / 10^40 % 10 = 7 := by
  decide +kernel

/-- A putative exception cannot have a seven in any retained column
of a shorter base. At six or more columns the side conditions survive. -/
theorem suffix (m : ℕ) (ten : m % 10 ≠ 0) (even : m % 2 = 0)
    (short : m % 1000000 ≠ 2)
    (miss : ¬ ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ m^k / 10^i % 10 = 7)
    (j : ℕ) (hj : 6 ≤ j) :
    let r := m % 10^j
    r % 10 ≠ 0 ∧ r % 2 = 0 ∧ r % 1000000 ≠ 2 ∧
    (∀ k i : ℕ, 1 ≤ k → k ≤ 14 → i < j → r^k / 10^i % 10 ≠ 7) := by
  have h : 1000000 ∣ 10^j := pow_dvd_pow 10 hj
  refine ⟨?_,?_,?_,?_⟩
  · rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 10 ∣ 1000000) h)]
    exact ten
  · rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 2 ∣ 1000000) h)]
    exact even
  · rw [Nat.mod_mod_of_dvd _ h]
    exact short
  · intro k i hk hl hi hit
    have eq : m ≡ m % 10^j [MOD 10^j] := (Nat.mod_mod _ _).symm
    have dvd : 10^i * 10 ∣ 10^j := by rw [← pow_succ]; exact pow_dvd_pow _ hi
    exact miss ⟨k,i,hk,hl,(column (eq.of_dvd dvd)).trans hit⟩

/-- A seven at position i forces a lower bound on the full power. -/
theorem size_of_hit {r k i j : ℕ} (hr : r % 10 ≠ 0) (hk : k ≤ 14) (hij : j ≤ i)
    (hit : r^k / 10^i % 10 = 7) : 7 * 10^j ≤ r^14 := by
  have h : 7 ≤ r^k / 10^i := hit ▸ Nat.mod_le _ _
  calc
    7 * 10^j ≤ 7 * 10^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hij)
    _ ≤ r^k / 10^i * 10^i := Nat.mul_le_mul_right _ h
    _ ≤ r^k := Nat.div_mul_le_self _ _
    _ ≤ r^14 := Nat.pow_le_pow_right (by omega) hk

/-- Four symbols in the ordinary decimal expansion of the residue modulo 10^41, including zero. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 10 ≠ 0 → m % 2 = 0 → m % 1000000 ≠ 2 →
    let a := Nat.digits 10 (m % 10^25)
    let b := Nat.digits 10 (m % 10^29)
    let c := Nat.digits 10 (m % 10^41)
    c.toFinset.card = 4 → 0 ∈ c →
    7 ≤ (a.map (fun d => if d = 0 then 0 else 1)).sum →
    21 ≤ b.sum → 4 ≤ b.toFinset.card →
    (∀ k i : ℕ, 1 ≤ k → k ≤ 14 → i < 41 → m^k / 10^i % 10 ≠ 7) →
    (∀ j : ℕ, 6 ≤ j → 10^j ≤ m →
      let r := m % 10^j
      7 * 10^j ≤ r^14 ∧ ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ j ≤ i ∧ r^k / 10^i % 10 = 7) →
    ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ 41 ≤ i ∧ m^k / 10^i % 10 = 7

/-- At least five symbols in that same expansion, ignoring any leading zeros. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 10 ≠ 0 → m % 2 = 0 → m % 1000000 ≠ 2 →
    let a := Nat.digits 10 (m % 10^25)
    let b := Nat.digits 10 (m % 10^29)
    let c := Nat.digits 10 (m % 10^41)
    5 ≤ c.toFinset.card →
    7 ≤ (a.map (fun d => if d = 0 then 0 else 1)).sum →
    21 ≤ b.sum → 4 ≤ b.toFinset.card →
    (∀ k i : ℕ, 1 ≤ k → k ≤ 14 → i < 41 → m^k / 10^i % 10 ≠ 7) →
    (∀ j : ℕ, 6 ≤ j → 10^j ≤ m →
      let r := m % 10^j
      7 * 10^j ≤ r^14 ∧ ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ j ≤ i ∧ r^k / 10^i % 10 = 7) →
    ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ 41 ≤ i ∧ m^k / 10^i % 10 = 7

/-- Use strong induction so that every proper suffix in the same branch
is known to hit. The seven in that power must lie above the cut. -/
theorem main : H1 → H2 → OMA.R_oeis_a391205_R1_H2_R1.H1 := by
  intro four many
  have solve (m : ℕ) (ten : m % 10 ≠ 0) (even : m % 2 = 0)
      (short : m % 1000000 ≠ 2) :
      ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ m^k / 10^i % 10 = 7 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_contra miss
      have cut := suffix m ten even short miss
      obtain ⟨a1,a2,a3,low⟩ := cut 25 (by decide)
      obtain ⟨b1,b2,b3,mid⟩ := cut 29 (by decide)
      obtain ⟨c1,c2,c3,top⟩ := cut 41 (by decide)
      have nz : 7 ≤ ((Nat.digits 10 (m % 10^25)).map
          (fun d => if d = 0 then 0 else 1)).sum := by
        by_contra! lt
        obtain ⟨k,i,hk,hl,hi,hit⟩ := sparse _ a1 a2 a3 (Nat.le_of_lt_succ lt)
        exact low k i hk hl hi hit
      have weight : 21 ≤ (Nat.digits 10 (m % 10^29)).sum := by
        by_contra! lt
        obtain ⟨k,i,hk,hl,hi,hit⟩ := light _ b1 b2 b3 (Nat.le_of_lt_succ lt)
        exact mid k i hk hl hi hit
      have abc : 4 ≤ (Nat.digits 10 (m % 10^29)).toFinset.card := by
        by_contra! lt
        obtain ⟨k,i,hk,hl,hi,hit⟩ := inventory _ true b1 b2 b3
          (Nat.le_of_lt_succ lt) (Or.inl rfl)
        exact mid k i hk hl hi hit
      have early : ∀ k i : ℕ, 1 ≤ k → k ≤ 14 → i < 41 → m^k / 10^i % 10 ≠ 7 :=
        fun k i hk hl _ hit => miss ⟨k,i,hk,hl,hit⟩
      have gaps (j : ℕ) (hj : 6 ≤ j) (size : 10^j ≤ m) :
          let r := m % 10^j
          7 * 10^j ≤ r^14 ∧ ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ j ≤ i ∧ r^k / 10^i % 10 = 7 := by
        obtain ⟨u,v,w,silent⟩ := cut j hj
        have lt := (Nat.mod_lt m (by positivity : 0 < 10^j)).trans_le size
        obtain ⟨k,i,hk,hl,hit⟩ := ih _ lt u v w
        have ji : j ≤ i := le_of_not_gt fun bad => silent k i hk hl bad hit
        exact ⟨size_of_hit u hl ji hit,k,i,hk,hl,ji,hit⟩
      have beyond : ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ 41 ≤ i ∧ m^k / 10^i % 10 = 7 := by
        let c := Nat.digits 10 (m % 10^41)
        by_cases large : 5 ≤ c.toFinset.card
        · exact many m ten even short large nz weight abc early gaps
        have pos : 4 ≤ c.toFinset.card := by
          by_contra! lt
          obtain ⟨k,i,hk,hl,hi,hit⟩ := inventory _ true c1 c2 c3
            (Nat.le_of_lt_succ lt) (Or.inl rfl)
          exact top k i hk hl (lt_trans hi (by decide : 29 < 41)) hit
        have eq : c.toFinset.card = 4 := by omega
        have zero : 0 ∈ c := by
          by_contra z
          obtain ⟨k,i,hk,hl,hi,hit⟩ := inventory _ false c1 c2 c3 eq.le (Or.inr z)
          exact top k i hk hl hi hit
        exact four m ten even short eq zero nz weight abc early gaps
      obtain ⟨k,i,hk,hl,_,hit⟩ := beyond
      exact miss ⟨k,i,hk,hl,hit⟩
  intro m _ ten even short _
  obtain ⟨k,i,_,hl,hit⟩ := solve m ten even short
  exact ⟨k,hl,mem7 i _ hit⟩

end OMA.R_oeis_a391205_R1_H2_R1_H1_R2

