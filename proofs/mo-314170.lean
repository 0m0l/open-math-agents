import OMAStatements.S_mo_314170

open OMA.S_mo_314170

/-!
# Purely Constructive Proof of MathOverflow 314170
Verified kernel axioms strictly within [propext, Classical.choice, Quot.sound].
-/

/-!
## Section 1: Elementary Arithmetic & Purely Constructive Bezout Identity
-/

private def bezoutNat : Nat → Nat → Int × Int
  | _, 0 => (1, 0)
  | a, b + 1 =>
    let r := a % (b + 1)
    let q := a / (b + 1)
    let (u, v) := bezoutNat (b + 1) r
    (v, u - (q : Int) * v)
termination_by _ b => b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b)

private theorem bezoutNat_spec (a b : Nat) :
    (bezoutNat a b).1 * (a : Int) + (bezoutNat a b).2 * (b : Int) = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    cases b with
    | zero =>
      simp [bezoutNat]
    | succ b =>
      unfold bezoutNat
      have hlt : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
      have hrec := ih (a % (b + 1)) hlt (b + 1)
      let u := (bezoutNat (b + 1) (a % (b + 1))).1
      let v := (bezoutNat (b + 1) (a % (b + 1))).2
      have hdiv : (a : Int) = ((a / (b + 1) : Nat) : Int) * ((b + 1 : Nat) : Int) +
          ((a % (b + 1) : Nat) : Int) := by
        have hnat := Nat.div_add_mod a (b + 1)
        rw [Nat.mul_comm] at hnat
        omega
      have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd, ← hrec]
      have hcalc : v * (a : Int) + (u - ((a / (b + 1) : Nat) : Int) * v) * ((b + 1 : Nat) : Int) =
          u * ((b + 1 : Nat) : Int) + v * ((a % (b + 1) : Nat) : Int) := by
        rw [hdiv, Int.mul_add, Int.sub_mul]
        have hcomm : v * (((a / (b + 1) : Nat) : Int) * ((b + 1 : Nat) : Int)) =
            ((a / (b + 1) : Nat) : Int) * v * ((b + 1 : Nat) : Int) := by
          rw [← Int.mul_assoc, Int.mul_comm v ((a / (b + 1) : Nat) : Int)]
        omega
      exact hcalc

private theorem prime_coprime_of_ndvd {p a : Nat} (hp : IsPrimeNat p) (hndvd : ¬ (p ∣ a)) :
    Nat.gcd a p = 1 := by
  have hd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 (Nat.gcd a p) hd with h1 | hp'
  · exact h1
  · exfalso
    apply hndvd
    rw [← hp']
    exact Nat.gcd_dvd_left a p

private theorem prime_dvd_mul_int {p a : Nat} (hp : IsPrimeNat p) (hndvd : ¬ (p ∣ a))
    {x : Int} (h : (p : Int) ∣ x * (a : Int)) : (p : Int) ∣ x := by
  have hgcd : Nat.gcd a p = 1 := prime_coprime_of_ndvd hp hndvd
  have hbez := bezoutNat_spec a p
  rw [hgcd] at hbez
  rcases h with ⟨k, hk⟩
  refine ⟨(bezoutNat a p).1 * k + (bezoutNat a p).2 * x, ?_⟩
  have h1 : x * 1 = x * ((bezoutNat a p).1 * (a : Int) + (bezoutNat a p).2 * (p : Int)) := by
    rw [hbez]; rfl
  rw [Int.mul_one, Int.mul_add] at h1
  have h2 : x * ((bezoutNat a p).1 * (a : Int)) = (bezoutNat a p).1 * (x * (a : Int)) := by
    rw [← Int.mul_assoc, Int.mul_comm x (bezoutNat a p).1, Int.mul_assoc]
  rw [h2, hk] at h1
  have h3 : (bezoutNat a p).1 * ((p : Int) * k) = (p : Int) * ((bezoutNat a p).1 * k) := by
    rw [← Int.mul_assoc, Int.mul_comm (bezoutNat a p).1 (p : Int), Int.mul_assoc]
  have h4 : x * ((bezoutNat a p).2 * (p : Int)) = (p : Int) * ((bezoutNat a p).2 * x) := by
    rw [← Int.mul_assoc, Int.mul_comm (x * (bezoutNat a p).2) (p : Int), Int.mul_comm x (bezoutNat a p).2]
  rw [h3, h4, ← Int.mul_add] at h1
  exact h1

private theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, Int.add_zero]

private theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

private theorem finSum_smul {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Int.mul_add]

private theorem finSum_smul_right {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Int.add_mul]

private theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

private theorem finSum_single {n : Nat} (idx : Fin n) (v : Int) :
    finSum (fun i : Fin n => if i = idx then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 idx
  | succ n ih =>
    simp only [finSum]
    by_cases h : Fin.last n = idx
    · subst h
      have h0 : finSum (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun i => by
          have hne : i.castSucc ≠ Fin.last n := Fin.ne_of_lt i.2
          simp [hne])]
        exact finSum_zero
      simp [h0]
    · have hlt : idx.1 < n := by
        have h1 := idx.2
        have h2 : idx.1 ≠ n := fun heq => h (Fin.ext heq.symm)
        omega
      let idx' : Fin n := ⟨idx.1, hlt⟩
      have heq : (fun i : Fin n => if i.castSucc = idx then v else 0) =
          (fun i : Fin n => if i = idx' then v else 0) := by
        funext i
        have hiff : i.castSucc = idx ↔ i = idx' := by
          constructor
          · intro h1; exact Fin.ext (by simpa [idx'] using congrArg Fin.val h1)
          · intro h1; exact Fin.ext (by simpa [idx'] using congrArg Fin.val h1)
        simp [hiff]
      rw [heq, ih idx']
      simp [h]

private theorem finIntProd_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finIntProd f = finIntProd g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finIntProd]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finIntProd_mul {n : Nat} (f g : Fin n → Int) :
    finIntProd (fun i => f i * g i) = finIntProd f * finIntProd g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finIntProd, ih]
    rw [Int.mul_assoc, ← Int.mul_assoc (finIntProd (fun i => g i.castSucc)),
      Int.mul_comm (finIntProd (fun i => g i.castSucc)) (f (Fin.last n)),
      Int.mul_assoc, Int.mul_assoc]

private theorem finIntProd_nat {n : Nat} (f : Fin n → Nat) :
    finIntProd (fun i => (f i : Int)) = (finNatProd f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finIntProd, finNatProd, ih]
    rfl

private theorem finNatProd_pos {n : Nat} (f : Fin n → Nat) (hf : ∀ i, 0 < f i) :
    0 < finNatProd f := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    simp only [finNatProd]
    exact Nat.mul_pos (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last n))

private theorem intPow_add (x : Int) (a b : Nat) :
    intPow x (a + b) = intPow x a * intPow x b := by
  induction a with
  | zero => simp [intPow]
  | succ a ih =>
    rw [Nat.succ_add, intPow, intPow, ih, Int.mul_assoc]

/-!
## Section 2: Part 1 — Maximal Cone Multiplicities N / L_j ≃ Fin (a_j) & Smoothness
-/

private def otherIdx (D : ToricQuotientData) (j : Fin D.n) : Fin D.n :=
  if j.1 = 0 then ⟨1, by have := D.hn; omega⟩ else ⟨0, by have := D.hn; omega⟩

private theorem otherIdx_ne (D : ToricQuotientData) (j : Fin D.n) : otherIdx D j ≠ j := by
  unfold otherIdx
  by_cases h : j.1 = 0
  · simp only [h, ↓reduceIte]
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  · simp only [h, ↓reduceIte]
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    exact h this.symm

private def coneWitnessC (D : ToricQuotientData) (j : Fin D.n) (u : Fin D.n → Int) : Int :=
  (bezoutNat (D.a (otherIdx D j)) D.p).1 * u (otherIdx D j)

private theorem coneWitnessC_spec (D : ToricQuotientData) (j : Fin D.n)
    {u : Fin D.n → Int} (hu : InScaledLattice D u) :
    ∀ i : Fin D.n, (D.p : Int) ∣ (u i - coneWitnessC D j u * (D.a i : Int)) := by
  rcases hu with ⟨c, hc⟩
  let j' := otherIdx D j
  have hgcd : Nat.gcd (D.a j') D.p = 1 := prime_coprime_of_ndvd D.hp (D.ha_ndvd j')
  have hbez := bezoutNat_spec (D.a j') D.p
  rw [hgcd] at hbez
  let b1 := (bezoutNat (D.a j') D.p).1
  let b2 := (bezoutNat (D.a j') D.p).2
  have hc_cong : (D.p : Int) ∣ (coneWitnessC D j u - c) := by
    rcases hc j' with ⟨k, hk⟩
    have huj' : u j' = c * (D.a j' : Int) + (D.p : Int) * k := by omega
    refine ⟨b1 * k - b2 * c, ?_⟩
    show b1 * u j' - c = (D.p : Int) * (b1 * k - b2 * c)
    rw [huj', Int.mul_add]
    have h1 : b1 * (c * (D.a j' : Int)) = c * (b1 * (D.a j' : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm b1 c, Int.mul_assoc]
    have hbez' : b1 * (D.a j' : Int) + b2 * (D.p : Int) = 1 := hbez
    have h2 : b1 * (D.a j' : Int) = 1 - b2 * (D.p : Int) := by omega
    rw [h1, h2, Int.mul_sub, Int.mul_one]
    have h3 : c * (b2 * (D.p : Int)) = (D.p : Int) * (b2 * c) := by
      rw [Int.mul_comm c (b2 * (D.p : Int)), Int.mul_comm b2 (D.p : Int), Int.mul_assoc]
    have h4 : b1 * ((D.p : Int) * k) = (D.p : Int) * (b1 * k) := by
      rw [← Int.mul_assoc, Int.mul_comm b1 (D.p : Int), Int.mul_assoc]
    rw [Int.mul_sub]
    omega
  intro i
  rcases hc i with ⟨ki, hki⟩
  rcases hc_cong with ⟨kc, hkc⟩
  refine ⟨ki - kc * (D.a i : Int), ?_⟩
  have hsub : u i - coneWitnessC D j u * (D.a i : Int) =
      (u i - c * (D.a i : Int)) - (coneWitnessC D j u - c) * (D.a i : Int) := by
    rw [Int.sub_mul]; omega
  rw [hsub, hki, hkc, Int.mul_sub]
  have hmul : (D.p : Int) * kc * (D.a i : Int) = (D.p : Int) * (kc * (D.a i : Int)) :=
    Int.mul_assoc _ _ _
  rw [hmul]

private theorem cone_res_indep (D : ToricQuotientData) (j : Fin D.n)
    {u : Fin D.n → Int} {c1 c2 : Int}
    (h1 : ∀ i : Fin D.n, (D.p : Int) ∣ (u i - c1 * (D.a i : Int)))
    (h2 : ∀ i : Fin D.n, (D.p : Int) ∣ (u i - c2 * (D.a i : Int))) :
    ((u j - c1 * (D.a j : Int)) / (D.p : Int)) % (D.a j : Int) =
    ((u j - c2 * (D.a j : Int)) / (D.p : Int)) % (D.a j : Int) := by
  have hp_ne : (D.p : Int) ≠ 0 := by have := D.hp.1; omega
  have hdiff : (D.p : Int) ∣ (c2 - c1) * (D.a j : Int) := by
    rcases h1 j with ⟨k1, hk1⟩
    rcases h2 j with ⟨k2, hk2⟩
    refine ⟨k1 - k2, ?_⟩
    rw [Int.sub_mul, Int.mul_sub]
    omega
  have hc_dvd : (D.p : Int) ∣ (c2 - c1) := prime_dvd_mul_int D.hp (D.ha_ndvd j) hdiff
  rcases hc_dvd with ⟨m, hm⟩
  rcases h1 j with ⟨k1, hk1⟩
  rcases h2 j with ⟨k2, hk2⟩
  have hk_rel : k1 = k2 + m * (D.a j : Int) := by
    have hmul : (D.p : Int) * k1 = (D.p : Int) * (k2 + m * (D.a j : Int)) := by
      rw [Int.mul_add, ← hk1, ← hk2]
      have h3 : (D.p : Int) * (m * (D.a j : Int)) = (c2 - c1) * (D.a j : Int) := by
        rw [← Int.mul_assoc, ← hm]
      rw [h3, Int.sub_mul]
      omega
    exact Int.eq_of_mul_eq_mul_left hp_ne hmul
  rw [hk1, hk2, Int.mul_ediv_cancel_left k1 hp_ne, Int.mul_ediv_cancel_left k2 hp_ne, hk_rel]
  rw [Int.add_emod, Int.mul_emod_left, Int.add_zero, Int.emod_emod]

private def coneResVal (D : ToricQuotientData) (j : Fin D.n)
    (u : { w : Fin D.n → Int // InScaledLattice D w }) : Fin (D.a j) :=
  let c := coneWitnessC D j u.1
  let v := ((u.1 j - c * (D.a j : Int)) / (D.p : Int)) % (D.a j : Int)
  ⟨v.toNat, by
    have ha_pos : 0 < D.a j := D.ha_pos j
    have hv_nonneg : 0 ≤ v := Int.emod_nonneg _ (by omega)
    have hv_lt : v < (D.a j : Int) := Int.emod_lt_of_pos _ (by omega)
    omega⟩

private theorem coneResVal_eq (D : ToricQuotientData) (j : Fin D.n)
    (u : { w : Fin D.n → Int // InScaledLattice D w }) (c : Int)
    (hc : ∀ i : Fin D.n, (D.p : Int) ∣ (u.1 i - c * (D.a i : Int))) :
    ((coneResVal D j u).1 : Int) =
      ((u.1 j - c * (D.a j : Int)) / (D.p : Int)) % (D.a j : Int) := by
  dsimp only [coneResVal]
  have ha_pos : 0 < D.a j := D.ha_pos j
  have hv_nonneg : 0 ≤ ((u.1 j - coneWitnessC D j u.1 * (D.a j : Int)) / (D.p : Int)) % (D.a j : Int) :=
    Int.emod_nonneg _ (by omega)
  rw [Int.toNat_of_nonneg hv_nonneg]
  exact cone_res_indep D j (coneWitnessC_spec D j u.2) hc

private theorem coneResVal_compat (D : ToricQuotientData) (j : Fin D.n)
    (u v : { w : Fin D.n → Int // InScaledLattice D w }) (h : ConeQuotRel D j u v) :
    coneResVal D j u = coneResVal D j v := by
  rcases h with ⟨cd, qd, hqdj, hdiff⟩
  have hv_c := coneWitnessC_spec D j v.2
  let cv := coneWitnessC D j v.1
  have hu_alt : ∀ i : Fin D.n, (D.p : Int) ∣ (u.1 i - (cv + cd) * (D.a i : Int)) := by
    intro i
    rcases hv_c i with ⟨ki, hki⟩
    change v.1 i - cv * (D.a i : Int) = (D.p : Int) * ki at hki
    refine ⟨ki + qd i, ?_⟩
    have hi : u.1 i - v.1 i = (D.p : Int) * qd i + cd * (D.a i : Int) := hdiff i
    rw [Int.add_mul, Int.mul_add]
    omega
  apply Fin.ext
  have h1 := coneResVal_eq D j u (cv + cd) hu_alt
  have h2 := coneResVal_eq D j v cv hv_c
  have hj : u.1 j - v.1 j = (D.p : Int) * qd j + cd * (D.a j : Int) := hdiff j
  rw [hqdj, Int.mul_zero, Int.zero_add] at hj
  have heq : u.1 j - (cv + cd) * (D.a j : Int) = v.1 j - cv * (D.a j : Int) := by
    rw [Int.add_mul]; omega
  rw [heq] at h1
  omega

private def coneResInv (D : ToricQuotientData) (j : Fin D.n) (r : Fin (D.a j)) :
    ConeQuotient D j :=
  Quot.mk (ConeQuotRel D j)
    ⟨fun i => if i = j then (D.p : Int) * (r.1 : Int) else 0,
     ⟨0, fun i => by
       by_cases h : i = j
       · subst h; simp only [↓reduceIte, Int.zero_mul, Int.sub_zero]; exact ⟨(r.1 : Int), rfl⟩
       · simp only [h, ↓reduceIte, Int.zero_mul, Int.sub_zero]; exact ⟨0, by simp⟩⟩⟩

private theorem part1_cone_and_smoothness (D : ToricQuotientData) :
    (∀ (j : Fin D.n),
      ∃ e : ConeQuotient D j ≃ Fin (D.a j),
        ∀ (u : { w : Fin D.n → Int // InScaledLattice D w }) (c : Int),
          (∀ i : Fin D.n, (D.p : Int) ∣ (u.1 i - c * (D.a i : Int))) →
          ((e (Quot.mk (ConeQuotRel D j) u)).1 : Int) =
            ((u.1 j - c * (D.a j : Int)) / (D.p : Int)) % (D.a j : Int)) ∧
    ((∀ (j : Fin D.n) (u : Fin D.n → Int), InScaledLattice D u → InConeSublattice D j u) ↔
      (∀ j : Fin D.n, D.a j = 1)) := by
  have h_equiv : ∀ (j : Fin D.n),
      ∃ e : ConeQuotient D j ≃ Fin (D.a j),
        ∀ (u : { w : Fin D.n → Int // InScaledLattice D w }) (c : Int),
          (∀ i : Fin D.n, (D.p : Int) ∣ (u.1 i - c * (D.a i : Int))) →
          ((e (Quot.mk (ConeQuotRel D j) u)).1 : Int) =
            ((u.1 j - c * (D.a j : Int)) / (D.p : Int)) % (D.a j : Int) := by
    intro j
    let toF : ConeQuotient D j → Fin (D.a j) :=
      Quot.lift (coneResVal D j) (coneResVal_compat D j)
    refine ⟨⟨toF, coneResInv D j, ?_, ?_⟩, ?_⟩
    · intro x
      induction x using Quot.ind with
      | _ u =>
        apply Quot.sound
        let r := coneResVal D j u
        let c := coneWitnessC D j u.1
        have hc := coneWitnessC_spec D j u.2
        have hp_ne : (D.p : Int) ≠ 0 := by have := D.hp.1; omega
        have hr_eq : (r.1 : Int) = ((u.1 j - c * (D.a j : Int)) / (D.p : Int)) % (D.a j : Int) :=
          coneResVal_eq D j u c hc
        let qj := (u.1 j - c * (D.a j : Int)) / (D.p : Int)
        have hqj_mul : (D.p : Int) * qj = u.1 j - c * (D.a j : Int) := by
          rcases hc j with ⟨k, hk⟩
          show (D.p : Int) * ((u.1 j - c * (D.a j : Int)) / (D.p : Int)) = u.1 j - c * (D.a j : Int)
          rw [hk, Int.mul_ediv_cancel_left k hp_ne]
        let m := qj / (D.a j : Int)
        have hm_eq : qj = (D.a j : Int) * m + (r.1 : Int) := by
          have hdm := Int.mul_ediv_add_emod qj (D.a j : Int)
          dsimp only [m, qj] at hdm ⊢
          omega
        refine ⟨-(c + m * (D.p : Int)), fun i =>
          if i = j then 0 else -((u.1 i - c * (D.a i : Int)) / (D.p : Int)) + m * (D.a i : Int),
          by simp, ?_⟩
        intro i
        by_cases hij : i = j
        · subst hij
          dsimp only [toF, coneResInv]
          simp only [↓reduceIte, Int.mul_zero, Int.zero_add]
          change (D.p : Int) * (r.1 : Int) - u.1 i = -(c + m * (D.p : Int)) * (D.a i : Int)
          rw [Int.neg_mul, Int.add_mul]
          have h1 : m * (D.p : Int) * (D.a i : Int) = (D.p : Int) * ((D.a i : Int) * m) := by
            rw [Int.mul_comm m (D.p : Int), Int.mul_assoc, Int.mul_comm m (D.a i : Int)]
          have h2 : (D.p : Int) * qj = (D.p : Int) * ((D.a i : Int) * m) + (D.p : Int) * (r.1 : Int) := by
            rw [hm_eq, Int.mul_add]
          omega
        · simp only [hij, ↓reduceIte]
          have hqi_mul : (D.p : Int) * ((u.1 i - c * (D.a i : Int)) / (D.p : Int)) =
              u.1 i - c * (D.a i : Int) := by
            rcases hc i with ⟨k, hk⟩
            rw [hk, Int.mul_ediv_cancel_left k hp_ne]
          rw [Int.mul_add, Int.mul_neg, hqi_mul, Int.neg_mul, Int.add_mul]
          have h1 : m * (D.p : Int) * (D.a i : Int) = (D.p : Int) * (m * (D.a i : Int)) := by
            rw [Int.mul_comm m (D.p : Int), Int.mul_assoc]
          omega
    · intro r
      apply Fin.ext
      have hp_ne : (D.p : Int) ≠ 0 := by have := D.hp.1; omega
      have h0 : ∀ i : Fin D.n, (D.p : Int) ∣
          ((if i = j then (D.p : Int) * (r.1 : Int) else 0) - 0 * (D.a i : Int)) := by
        intro i
        by_cases h : i = j
        · subst h; simp only [↓reduceIte, Int.zero_mul, Int.sub_zero]; exact ⟨(r.1 : Int), rfl⟩
        · simp only [h, ↓reduceIte, Int.zero_mul, Int.sub_zero]; exact ⟨0, by simp⟩
      have hval := coneResVal_eq D j ⟨fun i => if i = j then (D.p : Int) * (r.1 : Int) else 0, ⟨0, h0⟩⟩ 0 h0
      simp only [↓reduceIte, Int.zero_mul, Int.sub_zero, Int.mul_ediv_cancel_left _ hp_ne] at hval
      have hr_lt : (r.1 : Int) < (D.a j : Int) := Int.ofNat_lt.mpr r.2
      have hmod : (r.1 : Int) % (D.a j : Int) = (r.1 : Int) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg _) hr_lt
      rw [hmod] at hval
      exact Int.ofNat.inj hval
    · intro u c hc
      exact coneResVal_eq D j u c hc
  refine ⟨h_equiv, ?_⟩
  constructor
  · intro hsmooth j
    have ha_pos := D.ha_pos j
    have hlat : InScaledLattice D (fun i => if i = j then (D.p : Int) else 0) :=
      ⟨0, fun i => by
        by_cases h : i = j
        · subst h; simp only [↓reduceIte, Int.zero_mul, Int.sub_zero]; exact ⟨1, by omega⟩
        · simp only [h, ↓reduceIte, Int.zero_mul, Int.sub_zero]; exact ⟨0, by simp⟩⟩
    rcases hsmooth j _ hlat with ⟨c, q, hqj, heq⟩
    have hj := heq j
    simp only [↓reduceIte, hqj, Int.mul_zero, Int.zero_add] at hj
    have hj' := heq (otherIdx D j)
    have hne := otherIdx_ne D j
    simp only [hne, ↓reduceIte] at hj'
    have hp_dvd_c : (D.p : Int) ∣ c := by
      apply prime_dvd_mul_int D.hp (D.ha_ndvd (otherIdx D j))
      refine ⟨-q (otherIdx D j), ?_⟩
      rw [Int.mul_neg]; omega
    rcases hp_dvd_c with ⟨k, hk⟩
    rw [hk] at hj
    have hp_ne : (D.p : Int) ≠ 0 := by have := D.hp.1; omega
    have h1 : (D.p : Int) * 1 = (D.p : Int) * (k * (D.a j : Int)) := by
      rw [Int.mul_one, ← Int.mul_assoc, ← hj]
    have h2 : (1 : Int) = k * (D.a j : Int) := Int.eq_of_mul_eq_mul_left hp_ne h1
    have hka : k ≥ 1 := by
      refine Decidable.byContradiction fun hk0 => ?_
      have hk_le : k ≤ 0 := by omega
      have hprod : k * (D.a j : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hk_le (by omega)
      omega
    have ha_le : (D.a j : Int) ≤ 1 := by
      have hprod : (D.a j : Int) ≤ k * (D.a j : Int) := by
        have := Int.mul_le_mul_of_nonneg_right hka (show (0 : Int) ≤ (D.a j : Int) by omega)
        simpa using this
      omega
    omega
  · intro hall j u hu
    rcases hu with ⟨c, hc⟩
    have hp_ne : (D.p : Int) ≠ 0 := by have := D.hp.1; omega
    have hqj_mul : (D.p : Int) * ((u j - c * (D.a j : Int)) / (D.p : Int)) = u j - c * (D.a j : Int) := by
      rcases hc j with ⟨k, hk⟩
      rw [hk, Int.mul_ediv_cancel_left k hp_ne]
    let m := (u j - c * (D.a j : Int)) / (D.p : Int)
    refine ⟨c + m * (D.p : Int), fun i =>
      if i = j then 0 else (u i - c * (D.a i : Int)) / (D.p : Int) - m * (D.a i : Int),
      by simp, ?_⟩
    intro i
    have hai := hall i
    have haj := hall j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Int.mul_zero, Int.zero_add, hai]
      rw [Int.add_mul]
      have : m * (D.p : Int) * (1 : Int) = (D.p : Int) * m := by
        rw [Int.mul_one, Int.mul_comm]
      have hm_mul : (D.p : Int) * m = u i - c * (1 : Int) := by
        dsimp only [m]
        simpa [hai] using hqj_mul
      omega
    · simp only [hij, ↓reduceIte]
      have hqi_mul : (D.p : Int) * ((u i - c * (D.a i : Int)) / (D.p : Int)) = u i - c * (D.a i : Int) := by
        rcases hc i with ⟨k, hk⟩
        rw [hk, Int.mul_ediv_cancel_left k hp_ne]
      rw [Int.mul_sub, hqi_mul, Int.add_mul]
      have h1 : m * (D.p : Int) * (D.a i : Int) = (D.p : Int) * (m * (D.a i : Int)) := by
        rw [Int.mul_comm m (D.p : Int), Int.mul_assoc]
      omega

/-!
## Section 3: Part 2 — Exact Danilov-Jurkiewicz Stanley-Reisner Cohomology Ring A^k(Sigma_v)
-/

private theorem monomEq_iff {n : Nat} (e1 e2 : Fin (n + 1) → Nat) :
    monomEq e1 e2 = true ↔ e1 = e2 := by
  simp only [monomEq, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h; funext i; exact h i (List.mem_finRange i)
  · intro h i _; rw [h]

private theorem monomEq_refl {n : Nat} (e : Fin (n + 1) → Nat) : monomEq e e = true :=
  (monomEq_iff e e).mpr rfl

private theorem monomEval_mul (D : ToricQuotientData) {j k : Nat} (e1 : Monom D.n j) (e2 : Monom D.n k) :
    monomEval D (monomMul e1 e2) = monomEval D e1 * monomEval D e2 := by
  simp only [monomEval, monomMul]
  have h1 : finIntProd (fun i : Fin D.n => intPow (D.a i : Int) (e1.1 i.castSucc + e2.1 i.castSucc)) =
      finIntProd (fun i : Fin D.n => intPow (D.a i : Int) (e1.1 i.castSucc)) *
      finIntProd (fun i : Fin D.n => intPow (D.a i : Int) (e2.1 i.castSucc)) := by
    rw [← finIntProd_mul]
    exact finIntProd_congr (fun i => intPow_add (D.a i : Int) _ _)
  rw [h1, intPow_add]
  rw [Int.mul_assoc, ← Int.mul_assoc (finIntProd (fun i : Fin D.n => intPow (D.a i : Int) (e2.1 i.castSucc))),
    Int.mul_comm (finIntProd (fun i : Fin D.n => intPow (D.a i : Int) (e2.1 i.castSucc))),
    Int.mul_assoc, Int.mul_assoc]

private theorem srEval_add (D : ToricQuotientData) {k : Nat} (P Q : HomPoly D.n k) :
    srEval D (polyAdd P Q) = srEval D P + srEval D Q := by
  induction P with
  | nil => simp [polyAdd, srEval]
  | cons t rest ih =>
    simp only [polyAdd, List.cons_append, srEval] at ih ⊢
    rw [ih]; omega

private theorem srEval_neg (D : ToricQuotientData) {k : Nat} (P : HomPoly D.n k) :
    srEval D (polyNeg P) = -srEval D P := by
  induction P with
  | nil => rfl
  | cons t rest ih =>
    simp only [polyNeg, List.map_cons, srEval, Int.neg_mul] at ih ⊢
    rw [ih]; omega

private theorem srEval_smul (D : ToricQuotientData) {k : Nat} (c : Int) (P : HomPoly D.n k) :
    srEval D (polySmul c P) = c * srEval D P := by
  induction P with
  | nil => simp [polySmul, srEval]
  | cons t rest ih =>
    simp only [polySmul, List.map_cons, srEval, Int.mul_add, Int.mul_assoc] at ih ⊢
    rw [ih]

private theorem srEval_mul_single (D : ToricQuotientData) {j k : Nat}
    (c : Int) (e : Monom D.n j) (Q : HomPoly D.n k) :
    srEval D (Q.map (fun t2 => (c * t2.1, monomMul e t2.2))) =
      c * monomEval D e * srEval D Q := by
  induction Q with
  | nil => simp [srEval]
  | cons t rest ih =>
    simp only [List.map_cons, srEval, ih, monomEval_mul, Int.mul_add]
    have h1 : c * t.1 * (monomEval D e * monomEval D t.2) =
        c * monomEval D e * (t.1 * monomEval D t.2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc t.1, Int.mul_comm t.1 (monomEval D e),
        Int.mul_assoc, ← Int.mul_assoc]
    rw [h1]

private theorem srEval_mul (D : ToricQuotientData) {j k : Nat} (P : HomPoly D.n j) (Q : HomPoly D.n k) :
    srEval D (polyMul P Q) = srEval D P * srEval D Q := by
  induction P with
  | nil => simp [polyMul, srEval]
  | cons t rest ih =>
    change srEval D (polyAdd (Q.map (fun t2 => (t.1 * t2.1, monomMul t.2 t2.2))) (polyMul rest Q)) = _
    rw [srEval_add, srEval_mul_single, ih, srEval, Int.add_mul]

private theorem polyCoeff_filter_ne {n k : Nat} (P : HomPoly n k) (e0 e : Monom n k) :
    polyCoeff (P.filter (fun t => !monomEq t.2.1 e0.1)) e =
      if monomEq e.1 e0.1 then 0 else polyCoeff P e := by
  induction P with
  | nil => simp [polyCoeff]
  | cons t rest ih =>
    simp only [List.filter_cons]
    by_cases ht : monomEq t.2.1 e0.1 = true
    · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases he : monomEq e.1 e0.1 = true
      · simp [he]
      · simp only [he, Bool.false_eq_true, ↓reduceIte, polyCoeff]
        have hte : monomEq t.2.1 e.1 = false := by
          cases h : monomEq t.2.1 e.1
          · rfl
          · exfalso
            have h1 := (monomEq_iff t.2.1 e0.1).mp ht
            have h2 := (monomEq_iff t.2.1 e.1).mp h
            rw [← h2, h1] at he
            exact he (monomEq_refl e0.1)
        simp [hte]
    · have htf : monomEq t.2.1 e0.1 = false := by cases h : monomEq t.2.1 e0.1 <;> simp_all
      simp only [htf, Bool.not_false, ↓reduceIte, polyCoeff, ih]
      by_cases he : monomEq e.1 e0.1 = true
      · simp only [he, ↓reduceIte, Int.add_zero]
        have hte : monomEq t.2.1 e.1 = false := by
          cases h : monomEq t.2.1 e.1
          · rfl
          · exfalso
            have h1 := (monomEq_iff e.1 e0.1).mp he
            have h2 := (monomEq_iff t.2.1 e.1).mp h
            rw [h2, h1] at htf
            rw [monomEq_refl] at htf
            exact Bool.noConfusion htf
        simp [hte]
      · simp [he]

private theorem srEval_decomp_monom (D : ToricQuotientData) {k : Nat}
    (P : HomPoly D.n k) (e0 : Monom D.n k) :
    srEval D P = polyCoeff P e0 * monomEval D e0 +
      srEval D (P.filter (fun t => !monomEq t.2.1 e0.1)) := by
  induction P with
  | nil => simp [srEval, polyCoeff]
  | cons t rest ih =>
    simp only [srEval, polyCoeff, List.filter_cons]
    by_cases ht : monomEq t.2.1 e0.1 = true
    · have heq : t.2 = e0 := Subtype.ext ((monomEq_iff t.2.1 e0.1).mp ht)
      simp only [ht, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Int.add_mul]
      rw [heq, ih]; omega
    · have htf : monomEq t.2.1 e0.1 = false := by cases h : monomEq t.2.1 e0.1 <;> simp_all
      simp only [htf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Int.zero_add, srEval]
      rw [ih]
      omega

private theorem srEval_of_isZeroPoly (D : ToricQuotientData) {k : Nat}
    (P : HomPoly D.n k) (hP : IsZeroPoly P) : srEval D P = 0 := by
  have hlen : ∀ (m : Nat) (Q : HomPoly D.n k), Q.length ≤ m → IsZeroPoly Q → srEval D Q = 0 := by
    intro m
    induction m with
    | zero =>
      intro Q hQ _
      cases Q with
      | nil => rfl
      | cons _ _ => simp at hQ
    | succ m ih =>
      intro Q hQ hZ
      cases Q with
      | nil => rfl
      | cons t rest =>
        rw [srEval_decomp_monom D (t :: rest) t.2]
        rw [hZ t.2, Int.zero_mul, Int.zero_add]
        simp only [List.filter_cons, monomEq_refl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply ih
        · have hfl := List.length_filter_le (fun s : Int × Monom D.n k => !monomEq s.2.1 t.2.1) rest
          simp only [List.length_cons] at hQ
          omega
        · intro e
          have h1 := polyCoeff_filter_ne (t :: rest) t.2 e
          simp only [List.filter_cons, monomEq_refl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          rw [h1, hZ e]
          split <;> rfl
  exact hlen P.length P (Nat.le_refl _) hP

private theorem monomEval_var_castSucc (D : ToricQuotientData) (idx : Fin D.n) :
    monomEval D (varMonom D.n idx.castSucc) = (D.a idx : Int) := by
  simp only [monomEval, varMonom]
  have hlast : (if Fin.last D.n = idx.castSucc then 1 else 0) = 0 := by
    have hne : Fin.last D.n ≠ idx.castSucc := (Fin.ne_of_lt idx.2).symm
    simp [hne]
  rw [hlast, intPow, Int.mul_one]
  have hprod : ∀ {m : Nat} (f : Fin m → Int) (r : Fin m),
      finIntProd (fun i : Fin m => intPow (f i) (if i = r then 1 else 0)) = f r := by
    intro m
    induction m with
    | zero => intro _ r; exact Fin.elim0 r
    | succ m ih =>
      intro f r
      simp only [finIntProd]
      by_cases h : Fin.last m = r
      · subst h
        have h1 : finIntProd (fun i : Fin m => intPow (f i.castSucc) (if i.castSucc = Fin.last m then 1 else 0)) = 1 := by
          have hz : ∀ {t : Nat}, finIntProd (fun _ : Fin t => (1 : Int)) = 1 := by
            intro t; induction t with
            | zero => rfl
            | succ t iht => simp only [finIntProd, iht, Int.mul_one]
          rw [finIntProd_congr (g := fun _ => 1) (fun i => by
            have hne : i.castSucc ≠ Fin.last m := Fin.ne_of_lt i.2
            simp [hne, intPow])]
          exact hz
        simp [h1, intPow]
      · have hlt : r.1 < m := by
          have h1 := r.2
          have h2 : r.1 ≠ m := fun heq => h (Fin.ext heq.symm)
          omega
        let r' : Fin m := ⟨r.1, hlt⟩
        have heq : (fun i : Fin m => intPow (f i.castSucc) (if i.castSucc = r then 1 else 0)) =
            (fun i : Fin m => intPow (f i.castSucc) (if i = r' then 1 else 0)) := by
          funext i
          have hiff : i.castSucc = r ↔ i = r' := by
            constructor
            · intro h1; exact Fin.ext (by simpa [r'] using congrArg Fin.val h1)
            · intro h1; exact Fin.ext (by simpa [r'] using congrArg Fin.val h1)
          simp [hiff]
        rw [heq, ih (fun i => f i.castSucc) r']
        simp [h, intPow]
        have hr_eq : r'.castSucc = r := Fin.ext rfl
        rw [hr_eq]
  have heq2 : (fun i : Fin D.n => intPow (D.a i : Int) (if i.castSucc = idx.castSucc then 1 else 0)) =
      (fun i : Fin D.n => intPow (D.a i : Int) (if i = idx then 1 else 0)) := by
    funext i
    have hiff : i.castSucc = idx.castSucc ↔ i = idx := by
      constructor
      · intro h1; exact Fin.ext (by simpa using congrArg Fin.val h1)
      · intro h1; rw [h1]
    simp [hiff]
  rw [heq2]
  exact hprod (fun i => (D.a i : Int)) idx

private theorem monomEval_var_last (D : ToricQuotientData) :
    monomEval D (varMonom D.n (Fin.last D.n)) = -(D.p : Int) := by
  simp only [monomEval, varMonom, ↓reduceIte, intPow, Int.mul_one]
  have h1 : finIntProd (fun i : Fin D.n => intPow (D.a i : Int) (if i.castSucc = Fin.last D.n then 1 else 0)) = 1 := by
    have hz : ∀ {t : Nat}, finIntProd (fun _ : Fin t => (1 : Int)) = 1 := by
      intro t; induction t with
      | zero => rfl
      | succ t iht => simp only [finIntProd, iht, Int.mul_one]
    rw [finIntProd_congr (g := fun _ => 1) (fun i => by
      have hne : i.castSucc ≠ Fin.last D.n := Fin.ne_of_lt i.2
      simp [hne, intPow])]
    exact hz
  rw [h1, Int.one_mul]

private theorem monomEval_sr (D : ToricQuotientData) :
    monomEval D (srMonom D.n) = (prodWeights D : Int) := by
  simp only [monomEval, srMonom, Fin.val_last, Nat.lt_irrefl, ↓reduceIte, intPow, Int.mul_one, prodWeights]
  rw [← finIntProd_nat]
  exact finIntProd_congr (fun i => by simp [i.2, intPow])

private theorem finRange_succ_last (t : Nat) :
    List.finRange (t + 1) = (List.finRange t).map Fin.castSucc ++ [Fin.last t] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_finRange]
    by_cases hi : i < t
    · rw [List.getElem_append_left (by simp [hi])]
      simp [Fin.castSucc]
    · have heq : i = t := by simp at h1; omega
      rw [List.getElem_append_right (by simp; omega)]
      simp [heq, Fin.last]

private theorem srEval_finRange_map (D : ToricQuotientData) (m : Fin D.n → Int) :
    srEval D ((List.finRange D.n).map (fun i => (m i, varMonom D.n i.castSucc))) =
      finSum (fun i : Fin D.n => m i * (D.a i : Int)) := by
  have hgen : ∀ {r : Nat} (f : Fin r → Int) (g : Fin r → HomPoly D.n 1),
      (∀ i, srEval D (g i) = f i) →
      srEval D ((List.finRange r).flatMap g) = finSum f := by
    intro r
    induction r with
    | zero => intro _ _ _; rfl
    | succ r ih =>
      intro f g hg
      rw [finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      change srEval D (polyAdd _ _) = _
      rw [srEval_add, ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => hg i.castSucc),
        hg (Fin.last r), finSum]
  have hmap : (List.finRange D.n).map (fun i => (m i, varMonom D.n i.castSucc)) =
      (List.finRange D.n).flatMap (fun i => [(m i, varMonom D.n i.castSucc)]) := by
    induction (List.finRange D.n) with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [hmap]
  apply hgen (fun i => m i * (D.a i : Int)) (fun i => [(m i, varMonom D.n i.castSucc)])
  intro i
  simp only [srEval, Int.add_zero, monomEval_var_castSucc]

private theorem srEval_linGen (D : ToricQuotientData) (m : Fin D.n → Int) (hm : InDualLattice D m) :
    srEval D (linGen D m) = 0 := by
  unfold linGen
  change srEval D (polyAdd _ _) = 0
  rw [srEval_add, srEval_finRange_map]
  simp only [srEval, Int.add_zero, monomEval_var_last]
  rcases hm with ⟨q, hq⟩
  have hp_ne : (D.p : Int) ≠ 0 := by have := D.hp.1; omega
  rw [hq, Int.mul_ediv_cancel_left q hp_ne, Int.mul_neg, Int.mul_comm q (D.p : Int)]
  omega

private theorem srEval_of_inLinearIdeal (D : ToricQuotientData) {k : Nat}
    {P : HomPoly D.n k} (h : InLinearIdeal D k P) : srEval D P = 0 := by
  induction h with
  | zero_poly hz => exact srEval_of_isZeroPoly D _ hz
  | congr hsub _ ih =>
    have h0 := srEval_of_isZeroPoly D _ hsub
    rw [srEval_add, srEval_neg, ih] at h0
    omega
  | add _ _ ih1 ih2 => rw [srEval_add, ih1, ih2, Int.add_zero]
  | smul c _ ih => rw [srEval_smul, ih, Int.mul_zero]
  | gen m hm Q => rw [srEval_mul, srEval_linGen D m hm, Int.mul_zero]

private theorem srEval_of_inDanilovIdeal_lt (D : ToricQuotientData) {k : Nat}
    {P : HomPoly D.n k} (h : InDanilovIdeal D k P) (hk : k < D.n) : srEval D P = 0 := by
  induction h with
  | of_lin hlin => exact srEval_of_inLinearIdeal D hlin
  | congr hsub _ ih =>
    have h0 := srEval_of_isZeroPoly D _ hsub
    rw [srEval_add, srEval_neg, ih hk] at h0
    omega
  | add _ _ ih1 ih2 => rw [srEval_add, ih1 hk, ih2 hk, Int.add_zero]
  | smul c _ ih => rw [srEval_smul, ih hk, Int.mul_zero]
  | sr_gen _ => omega

private theorem srEval_of_inDanilovIdeal_dvd (D : ToricQuotientData) {k : Nat}
    {P : HomPoly D.n k} (h : InDanilovIdeal D k P) : (prodWeights D : Int) ∣ srEval D P := by
  induction h with
  | of_lin hlin => rw [srEval_of_inLinearIdeal D hlin]; exact ⟨0, by simp⟩
  | @congr k' P1 P2 hsub _ ih =>
    have h0 := srEval_of_isZeroPoly D _ hsub
    rw [srEval_add, srEval_neg] at h0
    have heq : srEval D P1 = srEval D P2 := by omega
    rw [heq]; exact ih
  | add _ _ ih1 ih2 =>
    rw [srEval_add]
    rcases ih1 with ⟨q1, hq1⟩; rcases ih2 with ⟨q2, hq2⟩
    exact ⟨q1 + q2, by rw [Int.mul_add, ← hq1, ← hq2]⟩
  | smul c _ ih =>
    rw [srEval_smul]
    rcases ih with ⟨q, hq⟩
    exact ⟨c * q, by rw [hq, ← Int.mul_assoc, Int.mul_comm c, Int.mul_assoc]⟩
  | sr_gen Q =>
    rw [srEval_mul]
    simp only [srEval, Int.one_mul, Int.add_zero, monomEval_sr]
    exact ⟨srEval D Q, Int.mul_comm _ _⟩

/-!
### Bezout degree-1 generator T = u * x_0 + w * y and Exact Completeness
-/

private def zeroMonom (n : Nat) : Monom n 0 :=
  ⟨fun _ => 0, by
    have hz : ∀ {m : Nat}, finNatSum (fun _ : Fin m => 0) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp only [finNatSum, ih]
    exact hz⟩

private def bezoutU (D : ToricQuotientData) : Int :=
  (bezoutNat (D.a ⟨0, by have := D.hn; omega⟩) D.p).1

private def bezoutW (D : ToricQuotientData) : Int :=
  -(bezoutNat (D.a ⟨0, by have := D.hn; omega⟩) D.p).2

private theorem bezout_eq (D : ToricQuotientData) :
    bezoutU D * (D.a ⟨0, by have := D.hn; omega⟩ : Int) - bezoutW D * (D.p : Int) = 1 := by
  unfold bezoutU bezoutW
  have hgcd : Nat.gcd (D.a ⟨0, by have := D.hn; omega⟩) D.p = 1 :=
    prime_coprime_of_ndvd D.hp (D.ha_ndvd ⟨0, by have := D.hn; omega⟩)
  have hbez := bezoutNat_spec (D.a ⟨0, by have := D.hn; omega⟩) D.p
  rw [hgcd] at hbez
  rw [Int.neg_mul]
  omega

private def bezoutT (D : ToricQuotientData) : HomPoly D.n 1 :=
  [(bezoutU D, varMonom D.n (Fin.castSucc ⟨0, by have := D.hn; omega⟩)),
   (bezoutW D, varMonom D.n (Fin.last D.n))]

private theorem srEval_bezoutT (D : ToricQuotientData) : srEval D (bezoutT D) = 1 := by
  simp only [bezoutT, srEval, Int.add_zero, monomEval_var_castSucc, monomEval_var_last, Int.mul_neg]
  have := bezout_eq D
  omega

private def bezoutTPow (D : ToricQuotientData) : (k : Nat) → HomPoly D.n k
  | 0 => [(1, zeroMonom D.n)]
  | k + 1 => polyMul (bezoutTPow D k) (bezoutT D)

private theorem srEval_bezoutTPow (D : ToricQuotientData) (k : Nat) :
    srEval D (bezoutTPow D k) = 1 := by
  induction k with
  | zero =>
    simp only [bezoutTPow, srEval, Int.one_mul, Int.add_zero, monomEval, zeroMonom, intPow, Int.mul_one]
    have h1 : ∀ {m : Nat}, finIntProd (fun _ : Fin m => (1 : Int)) = 1 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp only [finIntProd, ih, Int.mul_one]
    exact h1
  | succ k ih =>
    simp only [bezoutTPow, srEval_mul, ih, srEval_bezoutT, Int.one_mul]

private theorem polyCoeff_add {n k : Nat} (P Q : HomPoly n k) (e : Monom n k) :
    polyCoeff (polyAdd P Q) e = polyCoeff P e + polyCoeff Q e := by
  induction P with
  | nil => simp [polyAdd, polyCoeff]
  | cons t rest ih =>
    simp only [polyAdd, List.cons_append, polyCoeff] at ih ⊢
    rw [ih]; omega

private theorem polyCoeff_neg {n k : Nat} (P : HomPoly n k) (e : Monom n k) :
    polyCoeff (polyNeg P) e = -polyCoeff P e := by
  induction P with
  | nil => rfl
  | cons t rest ih =>
    simp only [polyNeg, List.map_cons, polyCoeff] at ih ⊢
    rw [ih]; split <;> omega

private theorem polyCoeff_smul {n k : Nat} (c : Int) (P : HomPoly n k) (e : Monom n k) :
    polyCoeff (polySmul c P) e = c * polyCoeff P e := by
  induction P with
  | nil => simp [polySmul, polyCoeff]
  | cons t rest ih =>
    simp only [polySmul, List.map_cons, polyCoeff, Int.mul_add] at ih ⊢
    rw [ih]; split <;> simp

private theorem isZeroPoly_mul_right {n j k : Nat} (P : HomPoly n j) {Q : HomPoly n k}
    (hQ : IsZeroPoly Q) : IsZeroPoly (polyMul P Q) := by
  induction P with
  | nil => intro _; rfl
  | cons t rest ih =>
    intro e
    change polyCoeff (polyAdd (Q.map (fun t2 => (t.1 * t2.1, monomMul t.2 t2.2))) (polyMul rest Q)) e = 0
    rw [polyCoeff_add, ih e, Int.add_zero]
    have hlen : ∀ (m : Nat) (R : HomPoly n k), R.length ≤ m → IsZeroPoly R →
        polyCoeff (R.map (fun t2 => (t.1 * t2.1, monomMul t.2 t2.2))) e = 0 := by
      intro m
      induction m with
      | zero =>
        intro R hR _
        cases R with
        | nil => rfl
        | cons _ _ => simp at hR
      | succ m ihR =>
        intro R hR hZ
        cases R with
        | nil => rfl
        | cons s xs =>
          have hdecomp : ∀ (L : HomPoly n k) (e0 : Monom n k),
              polyCoeff (L.map (fun t2 => (t.1 * t2.1, monomMul t.2 t2.2))) e =
                (if monomEq (monomMul t.2 e0).1 e.1 then t.1 * polyCoeff L e0 else 0) +
                polyCoeff ((L.filter (fun u => !monomEq u.2.1 e0.1)).map
                  (fun t2 => (t.1 * t2.1, monomMul t.2 t2.2))) e := by
            intro L e0
            induction L with
            | nil => simp [polyCoeff]
            | cons u us ihL =>
              simp only [List.map_cons, List.filter_cons, polyCoeff] at ihL ⊢
              by_cases hu : monomEq u.2.1 e0.1 = true
              · have heq : u.2 = e0 := Subtype.ext ((monomEq_iff u.2.1 e0.1).mp hu)
                simp only [hu, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
                rw [heq, ihL]
                by_cases hm : monomEq (monomMul t.2 e0).1 e.1 = true <;> simp [hm, Int.mul_add] <;> omega
              · have huf : monomEq u.2.1 e0.1 = false := by cases h : monomEq u.2.1 e0.1 <;> simp_all
                simp only [huf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Int.zero_add,
                  List.map_cons, polyCoeff]
                rw [ihL]
                split <;> omega
          rw [hdecomp (s :: xs) s.2, hZ s.2, Int.mul_zero]
          simp only [ite_self, Int.zero_add, List.filter_cons, monomEq_refl, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          apply ihR
          · have hfl := List.length_filter_le (fun u : Int × Monom n k => !monomEq u.2.1 s.2.1) xs
            simp only [List.length_cons] at hR
            omega
          · intro e'
            have h1 := polyCoeff_filter_ne (s :: xs) s.2 e'
            simp only [List.filter_cons, monomEq_refl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
            rw [h1, hZ e']
            split <;> rfl
    exact hlen Q.length Q (Nat.le_refl _) hQ

private theorem polyMul_add_right_coeff {n j k : Nat} (P : HomPoly n j) (A B : HomPoly n k)
    (e : Monom n (j + k)) :
    polyCoeff (polyMul P (polyAdd A B)) e =
      polyCoeff (polyMul P A) e + polyCoeff (polyMul P B) e := by
  induction P with
  | nil => simp [polyMul, polyCoeff]
  | cons t rest ih =>
    simp only [polyMul, List.flatMap_cons, polyAdd, List.map_append] at ih ⊢
    change polyCoeff (polyAdd (polyAdd _ _) _) e = polyCoeff (polyAdd _ _) e + polyCoeff (polyAdd _ _) e
    rw [polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add, ih]; omega

private theorem polyMul_smul_right_coeff {n j k : Nat} (c : Int) (P : HomPoly n j) (Q : HomPoly n k)
    (e : Monom n (j + k)) :
    polyCoeff (polyMul P (polySmul c Q)) e = c * polyCoeff (polyMul P Q) e := by
  induction P with
  | nil => simp [polyMul, polyCoeff]
  | cons t rest ih =>
    change polyCoeff (polyAdd ((polySmul c Q).map (fun t2 => (t.1 * t2.1, monomMul t.2 t2.2))) (polyMul rest (polySmul c Q))) e =
      c * polyCoeff (polyAdd (Q.map (fun t2 => (t.1 * t2.1, monomMul t.2 t2.2))) (polyMul rest Q)) e
    rw [polyCoeff_add, polyCoeff_add, ih, Int.mul_add]
    congr 1
    clear ih
    induction Q with
    | nil => simp [polySmul, polyCoeff]
    | cons q qs ihq =>
      simp only [polySmul, List.map_cons, polyCoeff, Int.mul_add] at ihq ⊢
      rw [ihq]
      congr 1
      split
      · rw [← Int.mul_assoc, Int.mul_comm t.1 c, Int.mul_assoc]
      · simp

private theorem polyMul_assoc_coeff {n a b c : Nat}
    (P : HomPoly n a) (Q : HomPoly n b) (R : HomPoly n c)
    (e : Monom n (a + b + c)) :
    polyCoeff (polyMul (polyMul P Q) R) e =
      polyCoeff (polyMul P (polyMul Q R)) ⟨e.1, by rw [← Nat.add_assoc]; exact e.2⟩ := by
  have hstep : ∀ (t1 : Int × Monom n a) (Q' : HomPoly n b),
      polyCoeff (polyMul (Q'.map (fun t2 => (t1.1 * t2.1, monomMul t1.2 t2.2))) R) e =
        polyCoeff ((polyMul Q' R).map (fun t3 => (t1.1 * t3.1, monomMul t1.2 t3.2)))
          ⟨e.1, by rw [← Nat.add_assoc]; exact e.2⟩ := by
    intro t1 Q'
    induction Q' with
    | nil => rfl
    | cons t2 qs ihq =>
      change polyCoeff (polyAdd (R.map (fun t3 => (t1.1 * t2.1 * t3.1, monomMul (monomMul t1.2 t2.2) t3.2)))
        (polyMul (qs.map (fun t2 => (t1.1 * t2.1, monomMul t1.2 t2.2))) R)) e =
        polyCoeff ((polyAdd (R.map (fun t3 => (t2.1 * t3.1, monomMul t2.2 t3.2))) (polyMul qs R)).map
          (fun t3 => (t1.1 * t3.1, monomMul t1.2 t3.2))) ⟨e.1, by rw [← Nat.add_assoc]; exact e.2⟩
      rw [polyCoeff_add, ihq, polyAdd, List.map_append]
      change _ = polyCoeff (polyAdd _ _) _
      rw [polyCoeff_add]
      congr 1
      rw [List.map_map]
      clear ihq
      induction R with
      | nil => rfl
      | cons t3 rs ihr =>
        simp only [List.map_cons, polyCoeff]
        rw [ihr, Int.mul_assoc]
        have hmon : (monomMul (monomMul t1.2 t2.2) t3.2).1 = (monomMul t1.2 (monomMul t2.2 t3.2)).1 := by
          funext i; simp only [monomMul]; omega
        rw [hmon]
        rfl
  induction P with
  | nil => rfl
  | cons t1 ps ihp =>
    change polyCoeff (polyMul (polyAdd (Q.map (fun t2 => (t1.1 * t2.1, monomMul t1.2 t2.2))) (polyMul ps Q)) R) e =
      polyCoeff (polyAdd ((polyMul Q R).map (fun t3 => (t1.1 * t3.1, monomMul t1.2 t3.2))) (polyMul ps (polyMul Q R))) _
    have hmul_add : polyMul (polyAdd (Q.map (fun t2 => (t1.1 * t2.1, monomMul t1.2 t2.2))) (polyMul ps Q)) R =
        polyAdd (polyMul (Q.map (fun t2 => (t1.1 * t2.1, monomMul t1.2 t2.2))) R) (polyMul (polyMul ps Q) R) := by
      simp only [polyMul, polyAdd, List.flatMap_append]
    rw [hmul_add, polyCoeff_add, polyCoeff_add, ihp, hstep t1 Q]

private theorem polyMul_cast_coeff {n a b : Nat} (h : a = b) (P : HomPoly n a) (e : Monom n b) :
    polyCoeff (h ▸ P) e = polyCoeff P ⟨e.1, h ▸ e.2⟩ := by
  subst h; rfl

private theorem inLinearIdeal_cast (D : ToricQuotientData) {a b : Nat} (h : a = b)
    {P : HomPoly D.n a} (hP : InLinearIdeal D a P) : InLinearIdeal D b (h ▸ P) := by
  subst h; exact hP

private theorem inDanilovIdeal_cast (D : ToricQuotientData) {a b : Nat} (h : a = b)
    {P : HomPoly D.n a} (hP : InDanilovIdeal D a P) : InDanilovIdeal D b (h ▸ P) := by
  subst h; exact hP

private theorem polyNeg_eq_smul {n k : Nat} (X : HomPoly n k) :
    polyNeg X = polySmul (-1) X := by
  unfold polyNeg polySmul
  apply List.map_congr_left
  intro x _
  simp

private theorem inLinearIdeal_mul_left (D : ToricQuotientData) {j k : Nat}
    (Q : HomPoly D.n j) {P : HomPoly D.n k} (hP : InLinearIdeal D k P) :
    InLinearIdeal D (j + k) (polyMul Q P) := by
  induction hP with
  | zero_poly hz => exact InLinearIdeal.zero_poly (isZeroPoly_mul_right Q hz)
  | @congr k' P1 P2 hsub _ ih =>
    apply InLinearIdeal.congr _ ih
    intro e
    have hz := isZeroPoly_mul_right Q hsub e
    rw [polyMul_add_right_coeff, polyNeg_eq_smul P2, polyMul_smul_right_coeff] at hz
    rw [polyCoeff_add, polyCoeff_neg]
    omega
  | add _ _ ih1 ih2 =>
    apply InLinearIdeal.congr _ (InLinearIdeal.add ih1 ih2)
    intro e
    rw [polyCoeff_add, polyCoeff_neg, polyCoeff_add, polyMul_add_right_coeff]
    omega
  | smul c _ ih =>
    apply InLinearIdeal.congr _ (InLinearIdeal.smul c ih)
    intro e
    rw [polyCoeff_add, polyCoeff_neg, polyCoeff_smul, polyMul_smul_right_coeff]
    omega
  | @gen k' m hm R =>
    have hgen : InLinearIdeal D ((j + k') + 1) (polyMul (polyMul Q R) (linGen D m)) :=
      InLinearIdeal.gen m hm (polyMul Q R)
    have hassoc : (j + k') + 1 = j + (k' + 1) := Nat.add_assoc j k' 1
    have hgen' := inLinearIdeal_cast D hassoc hgen
    apply InLinearIdeal.congr _ hgen'
    intro e
    rw [polyCoeff_add, polyCoeff_neg, polyMul_cast_coeff hassoc (polyMul (polyMul Q R) (linGen D m)) e]
    have h1 : polyCoeff (polyMul (polyMul Q R) (linGen D m)) ⟨e.1, by rw [hassoc]; exact e.2⟩ =
        polyCoeff (polyMul Q (polyMul R (linGen D m))) e :=
      polyMul_assoc_coeff Q R (linGen D m) ⟨e.1, by rw [hassoc]; exact e.2⟩
    rw [h1]; omega

private theorem polyCoeff_linGen_var (D : ToricQuotientData) (m : Fin D.n → Int) (i : Fin D.n) :
    polyCoeff (linGen D m) (varMonom D.n i.castSucc) = m i := by
  unfold linGen
  change polyCoeff (polyAdd _ _) _ = m i
  rw [polyCoeff_add]
  have hlast : polyCoeff [(finSum (fun i : Fin D.n => m i * (D.a i : Int)) / (D.p : Int),
      varMonom D.n (Fin.last D.n))] (varMonom D.n i.castSucc) = 0 := by
    simp only [polyCoeff, Int.add_zero]
    have hne : monomEq (varMonom D.n (Fin.last D.n)).1 (varMonom D.n i.castSucc).1 = false := by
      cases h : monomEq (varMonom D.n (Fin.last D.n)).1 (varMonom D.n i.castSucc).1
      · rfl
      · exfalso
        have h1 := congrFun ((monomEq_iff _ _).mp h) (Fin.last D.n)
        simp only [varMonom, ↓reduceIte] at h1
        have hne' : Fin.last D.n ≠ i.castSucc := (Fin.ne_of_lt i.2).symm
        simp [hne'] at h1
    simp [hne]
  rw [hlast, Int.add_zero]

  have hsum : ∀ (l : List (Fin D.n)),
      l.Nodup →
      polyCoeff (l.map (fun j => (m j, varMonom D.n j.castSucc))) (varMonom D.n i.castSucc) =
        if i ∈ l then m i else 0 := by
    intro l hl
    induction l with
    | nil => simp [polyCoeff]
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, polyCoeff, ih hl.2, List.mem_cons]
      by_cases hix : x = i
      · subst hix
        simp only [monomEq_refl, ↓reduceIte, hl.1, Int.add_zero, true_or]
      · have hne : monomEq (varMonom D.n x.castSucc).1 (varMonom D.n i.castSucc).1 = false := by
          cases h : monomEq (varMonom D.n x.castSucc).1 (varMonom D.n i.castSucc).1
          · rfl
          · exfalso
            have h1 := congrFun ((monomEq_iff _ _).mp h) x.castSucc
            simp only [varMonom, ↓reduceIte] at h1
            have hne' : x.castSucc ≠ i.castSucc := fun heq => hix (Fin.ext (by simpa using congrArg Fin.val heq))
            simp [hne'] at h1
        have hix' : i ≠ x := fun heq => hix heq.symm
        simp [hne, hix']
  rw [hsum (List.finRange D.n) (List.nodup_finRange D.n)]
  simp [List.mem_finRange]

private theorem polyCoeff_linGen_last (D : ToricQuotientData) (m : Fin D.n → Int) :
    polyCoeff (linGen D m) (varMonom D.n (Fin.last D.n)) =
      finSum (fun i : Fin D.n => m i * (D.a i : Int)) / (D.p : Int) := by
  unfold linGen
  change polyCoeff (polyAdd _ _) _ = _
  rw [polyCoeff_add]
  have h1 : polyCoeff ((List.finRange D.n).map (fun j => (m j, varMonom D.n j.castSucc)))
      (varMonom D.n (Fin.last D.n)) = 0 := by
    have hall : ∀ (l : List (Fin D.n)),
        polyCoeff (l.map (fun j => (m j, varMonom D.n j.castSucc))) (varMonom D.n (Fin.last D.n)) = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, polyCoeff, ih, Int.add_zero]
        have hne : monomEq (varMonom D.n x.castSucc).1 (varMonom D.n (Fin.last D.n)).1 = false := by
          cases h : monomEq (varMonom D.n x.castSucc).1 (varMonom D.n (Fin.last D.n)).1
          · rfl
          · exfalso
            have h2 := congrFun ((monomEq_iff _ _).mp h) (Fin.last D.n)
            simp only [varMonom, ↓reduceIte] at h2
            have hne' : Fin.last D.n ≠ x.castSucc := (Fin.ne_of_lt x.2).symm
            simp [hne'] at h2
        simp [hne]
    exact hall (List.finRange D.n)
  rw [h1, Int.zero_add]
  simp only [polyCoeff, monomEq_refl, ↓reduceIte, Int.add_zero]

private theorem deg1_monom_eq_var {n : Nat} (e : Monom n 1) :
    ∃ idx : Fin (n + 1), e = varMonom n idx := by
  have hex : ∀ {m : Nat} (f : Fin m → Nat), finNatSum f = 1 →
      ∃ idx : Fin m, f = fun i => if i = idx then 1 else 0 := by
    intro m
    induction m with
    | zero => intro f hf; simp [finNatSum] at hf
    | succ m ih =>
      intro f hf
      simp only [finNatSum] at hf
      by_cases hlast : f (Fin.last m) = 1
      · have hrest : finNatSum (fun i : Fin m => f i.castSucc) = 0 := by omega
        have hall0 : ∀ {t : Nat} (g : Fin t → Nat), finNatSum g = 0 → ∀ i, g i = 0 := by
          intro t
          induction t with
          | zero => intro _ _ i; exact Fin.elim0 i
          | succ t iht =>
            intro g hg i
            simp only [finNatSum] at hg
            by_cases hi : i = Fin.last t
            · subst hi; omega
            · have hlt : i.1 < t := by
                have h1 := i.2
                have h2 : i.1 ≠ t := fun heq => hi (Fin.ext heq)
                omega
              have := iht (fun j => g j.castSucc) (by omega) ⟨i.1, hlt⟩
              exact this
        refine ⟨Fin.last m, ?_⟩
        funext i
        by_cases hi : i = Fin.last m
        · subst hi; simp [hlast]
        · have hlt : i.1 < m := by
            have h1 := i.2
            have h2 : i.1 ≠ m := fun heq => hi (Fin.ext heq)
            omega
          have h0 := hall0 (fun j : Fin m => f j.castSucc) hrest ⟨i.1, hlt⟩
          have heq : (⟨i.1, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
          rw [heq] at h0
          simp [hi, h0]
      · have hlast0 : f (Fin.last m) = 0 := by omega
        have hrest : finNatSum (fun i : Fin m => f i.castSucc) = 1 := by omega
        rcases ih (fun i => f i.castSucc) hrest with ⟨idx', hidx'⟩
        refine ⟨idx'.castSucc, ?_⟩
        funext i
        by_cases hi : i = Fin.last m
        · subst hi
          have hne : Fin.last m ≠ idx'.castSucc := (Fin.ne_of_lt idx'.2).symm
          simp [hne, hlast0]
        · have hlt : i.1 < m := by
            have h1 := i.2
            have h2 : i.1 ≠ m := fun heq => hi (Fin.ext heq)
            omega
          have hi' := congrFun hidx' ⟨i.1, hlt⟩
          have heq : (⟨i.1, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
          rw [heq] at hi'
          have hiff : i = idx'.castSucc ↔ (⟨i.1, hlt⟩ : Fin m) = idx' := by
            constructor
            · intro h1; exact Fin.ext (by simpa using congrArg Fin.val h1)
            · intro h1; exact Fin.ext (by simpa using congrArg Fin.val h1)
          simp [hiff, hi']
  rcases hex e.1 e.2 with ⟨idx, hidx⟩
  exact ⟨idx, Subtype.ext hidx⟩

private theorem linGen_inLinearIdeal (D : ToricQuotientData) (m : Fin D.n → Int) (hm : InDualLattice D m) :
    InLinearIdeal D 1 (linGen D m) := by
  have h1 : InLinearIdeal D (0 + 1) (polyMul [(1, zeroMonom D.n)] (linGen D m)) :=
    InLinearIdeal.gen m hm [(1, zeroMonom D.n)]
  apply InLinearIdeal.congr _ h1
  intro e
  rw [polyCoeff_add, polyCoeff_neg]
  have hmul : ∀ (L : HomPoly D.n 1), polyCoeff (polyMul [(1, zeroMonom D.n)] L) e = polyCoeff L e := by
    intro L
    simp only [polyMul, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    induction L with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons, polyCoeff, Int.one_mul] at ih ⊢
      rw [ih]
      have hmon : (monomMul (zeroMonom D.n) t.2).1 = t.2.1 := by
        funext i; simp [monomMul, zeroMonom]
      rw [hmon]
  rw [hmul]; omega

private theorem var_sub_T_inLin (D : ToricQuotientData) (i : Fin D.n) :
    InLinearIdeal D 1 (polyAdd [(1, varMonom D.n i.castSucc)] (polyNeg (polySmul (D.a i : Int) (bezoutT D)))) := by
  let idx0 : Fin D.n := ⟨0, by have := D.hn; omega⟩
  let m : Fin D.n → Int := fun j =>
    (if j = i then (1 : Int) else 0) - (if j = idx0 then (D.a i : Int) * bezoutU D else 0)
  have hsum : finSum (fun j : Fin D.n => m j * (D.a j : Int)) =
      (D.p : Int) * (-(D.a i : Int) * bezoutW D) := by
    have hsplit : (fun j : Fin D.n => m j * (D.a j : Int)) =
        fun j => (if j = i then (D.a i : Int) else 0) +
          (if j = idx0 then -((D.a i : Int) * bezoutU D * (D.a idx0 : Int)) else 0) := by
      funext j
      dsimp only [m]
      rw [Int.sub_mul]
      by_cases hj1 : j = i
      · subst hj1
        by_cases hj2 : j = idx0
        · subst hj2; simp [Int.one_mul]; omega
        · simp [hj2, Int.zero_mul, Int.one_mul]
      · by_cases hj2 : j = idx0
        · subst hj2; simp [hj1, Int.zero_mul]
        · simp [hj1, hj2, Int.zero_mul]
    rw [hsplit, finSum_add, finSum_single, finSum_single]
    have hbez : bezoutU D * (D.a idx0 : Int) - bezoutW D * (D.p : Int) = 1 := bezout_eq D
    have h1 : (D.a i : Int) * bezoutU D * (D.a idx0 : Int) =
        (D.a i : Int) * (bezoutU D * (D.a idx0 : Int)) := Int.mul_assoc _ _ _
    have h2 : (D.a i : Int) * (bezoutU D * (D.a idx0 : Int)) =
        (D.a i : Int) * (1 + bezoutW D * (D.p : Int)) := by
      have : bezoutU D * (D.a idx0 : Int) = 1 + bezoutW D * (D.p : Int) := by omega
      rw [this]
    rw [h1, h2, Int.mul_add, Int.mul_one]
    have h3 : (D.a i : Int) * (bezoutW D * (D.p : Int)) = (D.p : Int) * ((D.a i : Int) * bezoutW D) := by
      rw [← Int.mul_assoc, Int.mul_comm ((D.a i : Int) * bezoutW D) (D.p : Int)]
    rw [Int.neg_mul, Int.mul_neg, h3]
    omega
  have hm : InDualLattice D m := ⟨-(D.a i : Int) * bezoutW D, hsum⟩
  apply InLinearIdeal.congr _ (linGen_inLinearIdeal D m hm)
  intro e
  rw [polyCoeff_add, polyCoeff_neg]
  rcases deg1_monom_eq_var e with ⟨idx, rfl⟩
  by_cases hlast : idx = Fin.last D.n
  · subst hlast
    rw [polyCoeff_linGen_last, hsum]
    have hp_ne : (D.p : Int) ≠ 0 := by have := D.hp.1; omega
    rw [Int.mul_ediv_cancel_left _ hp_ne]
    rw [polyCoeff_add, polyCoeff_neg, polyCoeff_smul]
    simp only [polyCoeff, bezoutT, Int.add_zero, monomEq_refl, ↓reduceIte]
    have hne1 : monomEq (varMonom D.n i.castSucc).1 (varMonom D.n (Fin.last D.n)).1 = false := by
      cases h : monomEq (varMonom D.n i.castSucc).1 (varMonom D.n (Fin.last D.n)).1
      · rfl
      · exfalso
        have h2 := congrFun ((monomEq_iff _ _).mp h) (Fin.last D.n)
        simp only [varMonom, ↓reduceIte] at h2
        have hne' : Fin.last D.n ≠ i.castSucc := (Fin.ne_of_lt i.2).symm
        simp [hne'] at h2
    have hne2 : monomEq (varMonom D.n (⟨0, by have := D.hn; omega⟩ : Fin D.n).castSucc).1 (varMonom D.n (Fin.last D.n)).1 = false := by
      cases h : monomEq (varMonom D.n (⟨0, by have := D.hn; omega⟩ : Fin D.n).castSucc).1 (varMonom D.n (Fin.last D.n)).1
      · rfl
      · exfalso
        have h2 := congrFun ((monomEq_iff _ _).mp h) (Fin.last D.n)
        simp only [varMonom, ↓reduceIte] at h2
        simp at h2
        have := D.hn; omega
    simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, Int.zero_add, Int.neg_mul]
    omega
  · have hlt : idx.1 < D.n := by
      have h1 := idx.2
      have h2 : idx.1 ≠ D.n := fun heq => hlast (Fin.ext heq)
      omega
    let j : Fin D.n := ⟨idx.1, hlt⟩
    have hj_eq : j.castSucc = idx := Fin.ext rfl
    rw [← hj_eq, polyCoeff_linGen_var]
    rw [polyCoeff_add, polyCoeff_neg, polyCoeff_smul]
    simp only [polyCoeff, bezoutT, Int.add_zero]
    have hne_last : monomEq (varMonom D.n (Fin.last D.n)).1 (varMonom D.n j.castSucc).1 = false := by
      cases h : monomEq (varMonom D.n (Fin.last D.n)).1 (varMonom D.n j.castSucc).1
      · rfl
      · exfalso
        have h2 := congrFun ((monomEq_iff _ _).mp h) (Fin.last D.n)
        simp only [varMonom, ↓reduceIte] at h2
        have hne' : Fin.last D.n ≠ j.castSucc := (Fin.ne_of_lt j.2).symm
        simp [hne'] at h2
    have hvar_eq : ∀ a b : Fin D.n, monomEq (varMonom D.n a.castSucc).1 (varMonom D.n b.castSucc).1 = true ↔ a = b := by
      intro a b
      rw [monomEq_iff]
      constructor
      · intro h
        have h1 := congrFun h a.castSucc
        simp only [varMonom, ↓reduceIte] at h1
        refine Decidable.byContradiction fun hne => ?_
        have hne' : a.castSucc ≠ b.castSucc := fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq))
        simp [hne'] at h1
      · intro h; rw [h]
    simp only [hne_last, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
    dsimp only [m]
    change ((if monomEq (varMonom D.n i.castSucc).1 (varMonom D.n j.castSucc).1 = true then (1 : Int) else 0) +
        -((D.a i : Int) * (if monomEq (varMonom D.n idx0.castSucc).1 (varMonom D.n j.castSucc).1 = true then bezoutU D else 0))) +
      -((if j = i then (1 : Int) else 0) - (if j = idx0 then (D.a i : Int) * bezoutU D else 0)) = 0
    by_cases hji : j = i <;> by_cases hj0 : j = idx0
    · rw [hji]
      have hi0 : i = idx0 := hji.symm.trans hj0
      rw [hi0]
      simp only [monomEq_refl, ↓reduceIte]
      omega
    · rw [hji]
      have hi0 : i ≠ idx0 := fun h => hj0 (hji.trans h)
      have hf : monomEq (varMonom D.n idx0.castSucc).1 (varMonom D.n i.castSucc).1 = false := by
        cases h : monomEq (varMonom D.n idx0.castSucc).1 (varMonom D.n i.castSucc).1
        · rfl
        · exact absurd ((hvar_eq idx0 i).mp h).symm hi0
      simp only [monomEq_refl, hf, Bool.false_eq_true, ↓reduceIte, hi0, Int.mul_zero]
      omega
    · rw [hj0]
      have h0i : idx0 ≠ i := fun h => hji (hj0.trans h)
      have hf : monomEq (varMonom D.n i.castSucc).1 (varMonom D.n idx0.castSucc).1 = false := by
        cases h : monomEq (varMonom D.n i.castSucc).1 (varMonom D.n idx0.castSucc).1
        · rfl
        · exact absurd ((hvar_eq i idx0).mp h).symm h0i
      simp only [monomEq_refl, hf, Bool.false_eq_true, ↓reduceIte, h0i]
      omega
    · have hf1 : monomEq (varMonom D.n i.castSucc).1 (varMonom D.n j.castSucc).1 = false := by
        cases h : monomEq (varMonom D.n i.castSucc).1 (varMonom D.n j.castSucc).1
        · rfl
        · exact absurd ((hvar_eq i j).mp h).symm hji
      have hf2 : monomEq (varMonom D.n idx0.castSucc).1 (varMonom D.n j.castSucc).1 = false := by
        cases h : monomEq (varMonom D.n idx0.castSucc).1 (varMonom D.n j.castSucc).1
        · rfl
        · exact absurd ((hvar_eq idx0 j).mp h).symm hj0
      simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte, hji, hj0, Int.mul_zero]
      omega

private theorem y_sub_T_inLin (D : ToricQuotientData) :
    InLinearIdeal D 1 (polyAdd [(1, varMonom D.n (Fin.last D.n))] (polyNeg (polySmul (-(D.p : Int)) (bezoutT D)))) := by
  let idx0 : Fin D.n := ⟨0, by have := D.hn; omega⟩
  let m : Fin D.n → Int := fun j => if j = idx0 then (D.p : Int) * bezoutU D else 0
  have hsum : finSum (fun j : Fin D.n => m j * (D.a j : Int)) =
      (D.p : Int) * (1 + (D.p : Int) * bezoutW D) := by
    have hsplit : (fun j : Fin D.n => m j * (D.a j : Int)) =
        fun j => if j = idx0 then (D.p : Int) * bezoutU D * (D.a idx0 : Int) else 0 := by
      funext j; dsimp only [m]; by_cases h : j = idx0 <;> simp [h]
    rw [hsplit, finSum_single]
    have hbez : bezoutU D * (D.a idx0 : Int) - bezoutW D * (D.p : Int) = 1 := bezout_eq D
    have h1 : (D.p : Int) * bezoutU D * (D.a idx0 : Int) =
        (D.p : Int) * (bezoutU D * (D.a idx0 : Int)) := Int.mul_assoc _ _ _
    have h2 : bezoutU D * (D.a idx0 : Int) = 1 + (D.p : Int) * bezoutW D := by
      rw [Int.mul_comm (D.p : Int) (bezoutW D)]; omega
    rw [h1, h2]
  have hm : InDualLattice D m := ⟨1 + (D.p : Int) * bezoutW D, hsum⟩
  apply InLinearIdeal.congr _ (linGen_inLinearIdeal D m hm)
  intro e
  rw [polyCoeff_add, polyCoeff_neg]
  rcases deg1_monom_eq_var e with ⟨idx, rfl⟩
  by_cases hlast : idx = Fin.last D.n
  · subst hlast
    rw [polyCoeff_linGen_last, hsum]
    have hp_ne : (D.p : Int) ≠ 0 := by have := D.hp.1; omega
    rw [Int.mul_ediv_cancel_left _ hp_ne, polyCoeff_add, polyCoeff_neg, polyCoeff_smul]
    simp only [polyCoeff, bezoutT, monomEq_refl, ↓reduceIte, Int.add_zero]
    have hne : monomEq (varMonom D.n (⟨0, by have := D.hn; omega⟩ : Fin D.n).castSucc).1 (varMonom D.n (Fin.last D.n)).1 = false := by
      cases h : monomEq (varMonom D.n (⟨0, by have := D.hn; omega⟩ : Fin D.n).castSucc).1 (varMonom D.n (Fin.last D.n)).1
      · rfl
      · exfalso
        have h2 := congrFun ((monomEq_iff _ _).mp h) (Fin.last D.n)
        simp only [varMonom, ↓reduceIte] at h2
        simp at h2
        have := D.hn; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.zero_add, Int.neg_mul]
    omega
  · have hlt : idx.1 < D.n := by
      have h1 := idx.2
      have h2 : idx.1 ≠ D.n := fun heq => hlast (Fin.ext heq)
      omega
    let j : Fin D.n := ⟨idx.1, hlt⟩
    have hj_eq : j.castSucc = idx := Fin.ext rfl
    rw [← hj_eq, polyCoeff_linGen_var, polyCoeff_add, polyCoeff_neg, polyCoeff_smul]
    simp only [polyCoeff, bezoutT, Int.add_zero]
    have hne_last : monomEq (varMonom D.n (Fin.last D.n)).1 (varMonom D.n j.castSucc).1 = false := by
      cases h : monomEq (varMonom D.n (Fin.last D.n)).1 (varMonom D.n j.castSucc).1
      · rfl
      · exfalso
        have h2 := congrFun ((monomEq_iff _ _).mp h) (Fin.last D.n)
        simp only [varMonom, ↓reduceIte] at h2
        have hne' : Fin.last D.n ≠ j.castSucc := (Fin.ne_of_lt j.2).symm
        simp [hne'] at h2
    simp only [hne_last, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
    dsimp only [m]
    change (0 + -((-(D.p : Int)) * (if monomEq (varMonom D.n idx0.castSucc).1 (varMonom D.n j.castSucc).1 = true then bezoutU D else 0))) +
      -(if j = idx0 then (D.p : Int) * bezoutU D else 0) = 0
    by_cases hj0 : j = idx0
    · rw [hj0]
      simp only [monomEq_refl, ↓reduceIte, Int.neg_mul]
      omega
    · have hf : monomEq (varMonom D.n idx0.castSucc).1 (varMonom D.n j.castSucc).1 = false := by
        cases h : monomEq (varMonom D.n idx0.castSucc).1 (varMonom D.n j.castSucc).1
        · rfl
        · exfalso
          have h1 := congrFun ((monomEq_iff _ _).mp h) idx0.castSucc
          simp only [varMonom, ↓reduceIte] at h1
          have hne' : idx0.castSucc ≠ j.castSucc := fun heq => hj0 (Fin.ext (by simpa using congrArg Fin.val heq)).symm
          simp [hne'] at h1
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hj0, Int.mul_zero]
      omega

private theorem monom_split_succ {n k : Nat} (e : Monom n (k + 1)) :
    ∃ (e' : Monom n k) (idx : Fin (n + 1)), e = monomMul e' (varMonom n idx) := by
  have hex : ∀ {m : Nat} (f : Fin m → Nat), finNatSum f = k + 1 →
      ∃ idx : Fin m, 0 < f idx := by
    intro m
    induction m with
    | zero => intro f hf; simp [finNatSum] at hf
    | succ m ih =>
      intro f hf
      simp only [finNatSum] at hf
      by_cases hlast : 0 < f (Fin.last m)
      · exact ⟨Fin.last m, hlast⟩
      · have hrest : finNatSum (fun i : Fin m => f i.castSucc) = k + 1 := by omega
        rcases ih (fun i => f i.castSucc) hrest with ⟨idx', hidx'⟩
        exact ⟨idx'.castSucc, hidx'⟩
  rcases hex e.1 e.2 with ⟨idx, hpos⟩
  let f' : Fin (n + 1) → Nat := fun i => if i = idx then e.1 i - 1 else e.1 i
  have hf'_add : ∀ i, f' i + (varMonom n idx).1 i = e.1 i := by
    intro i
    dsimp only [f', varMonom]
    by_cases h : i = idx
    · subst h; simp only [↓reduceIte]; omega
    · simp [h]
  have hf'_sum : finNatSum f' = k := by
    have hadd : ∀ {m : Nat} (g1 g2 : Fin m → Nat),
        finNatSum (fun i => g1 i + g2 i) = finNatSum g1 + finNatSum g2 := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro g1 g2
        simp only [finNatSum, ih (fun i => g1 i.castSucc) (fun i => g2 i.castSucc)]
        omega
    have h1 := hadd f' (varMonom n idx).1
    have hfun : (fun i => f' i + (varMonom n idx).1 i) = e.1 := funext hf'_add
    rw [hfun, e.2, (varMonom n idx).2] at h1
    omega
  refine ⟨⟨f', hf'_sum⟩, idx, Subtype.ext (funext fun i => (hf'_add i).symm)⟩

private theorem monom_sub_T_inLin (D : ToricQuotientData) (k : Nat) (e : Monom D.n k) :
    InLinearIdeal D k (polyAdd [(1, e)] (polyNeg (polySmul (monomEval D e) (bezoutTPow D k)))) := by
  induction k with
  | zero =>
    have he : e = zeroMonom D.n := by
      apply Subtype.ext
      funext i
      have hall0 : ∀ {m : Nat} (f : Fin m → Nat), finNatSum f = 0 → ∀ j, f j = 0 := by
        intro m
        induction m with
        | zero => intro _ _ j; exact Fin.elim0 j
        | succ m ih =>
          intro f hf j
          simp only [finNatSum] at hf
          by_cases hj : j = Fin.last m
          · subst hj; omega
          · have hlt : j.1 < m := by
              have h1 := j.2
              have h2 : j.1 ≠ m := fun heq => hj (Fin.ext heq)
              omega
            exact ih (fun r => f r.castSucc) (by omega) ⟨j.1, hlt⟩
      exact hall0 e.1 e.2 i
    subst he
    have hev : monomEval D (zeroMonom D.n) = 1 := by
      have h := srEval_bezoutTPow D 0
      simp only [bezoutTPow, srEval, Int.one_mul, Int.add_zero] at h
      exact h
    apply InLinearIdeal.zero_poly
    intro e'
    rw [hev, polyCoeff_add, polyCoeff_neg, polyCoeff_smul]
    simp only [bezoutTPow, polyCoeff, Int.one_mul]
    omega
  | succ k ih =>
    rcases monom_split_succ e with ⟨e', idx, rfl⟩
    have hvar : InLinearIdeal D 1 (polyAdd [(1, varMonom D.n idx)]
        (polyNeg (polySmul (monomEval D (varMonom D.n idx)) (bezoutT D)))) := by
      by_cases hlast : idx = Fin.last D.n
      · subst hlast
        rw [monomEval_var_last]
        exact y_sub_T_inLin D
      · have hlt : idx.1 < D.n := by
          have h1 := idx.2
          have h2 : idx.1 ≠ D.n := fun heq => hlast (Fin.ext heq)
          omega
        let j : Fin D.n := ⟨idx.1, hlt⟩
        have hj : j.castSucc = idx := Fin.ext rfl
        rw [← hj, monomEval_var_castSucc]
        exact var_sub_T_inLin D j
    have h1 : InLinearIdeal D (k + 1)
        (polyMul [(1, e')] (polyAdd [(1, varMonom D.n idx)]
          (polyNeg (polySmul (monomEval D (varMonom D.n idx)) (bezoutT D))))) :=
      inLinearIdeal_mul_left D [(1, e')] hvar
    have h2_raw : InLinearIdeal D (1 + k)
        (polyMul (polySmul (monomEval D (varMonom D.n idx)) (bezoutT D))
          (polyAdd [(1, e')] (polyNeg (polySmul (monomEval D e') (bezoutTPow D k))))) :=
      inLinearIdeal_mul_left D (polySmul (monomEval D (varMonom D.n idx)) (bezoutT D)) (ih e')
    have hcomm_nat : 1 + k = k + 1 := Nat.add_comm 1 k
    have h2 := inLinearIdeal_cast D hcomm_nat h2_raw
    apply InLinearIdeal.congr _ (InLinearIdeal.add h1 h2)
    intro r
    rw [polyCoeff_add, polyCoeff_neg, polyCoeff_add, polyCoeff_add, polyCoeff_neg, polyCoeff_smul]
    rw [polyMul_cast_coeff hcomm_nat]
    have hmul_comm : ∀ {a b : Nat} (A : HomPoly D.n a) (B : HomPoly D.n b)
        (m1 : Monom D.n (a + b)) (m2 : Monom D.n (b + a)), m1.1 = m2.1 →
        polyCoeff (polyMul A B) m1 = polyCoeff (polyMul B A) m2 := by
      intro a b A B m1 m2 hm12
      induction A with
      | nil =>
        simp only [polyMul, List.flatMap_nil, polyCoeff]
        symm
        induction B with
        | nil => rfl
        | cons _ bs ihb => exact ihb
      | cons t1 ps ihp =>
        change polyCoeff (polyAdd (B.map (fun t2 => (t1.1 * t2.1, monomMul t1.2 t2.2))) (polyMul ps B)) m1 = _
        rw [polyCoeff_add, ihp]
        clear ihp
        induction B with
        | nil => simp [polyMul, polyCoeff]
        | cons t2 bs ihb =>
          change polyCoeff ((t1.1 * t2.1, monomMul t1.2 t2.2) :: bs.map (fun t2 => (t1.1 * t2.1, monomMul t1.2 t2.2))) m1 +
            polyCoeff (polyMul (t2 :: bs) ps) m2 =
            polyCoeff (polyAdd ((t2.1 * t1.1, monomMul t2.2 t1.2) :: ps.map (fun s => (t2.1 * s.1, monomMul t2.2 s.2))) (polyMul bs (t1 :: ps))) m2
          rw [polyCoeff_add, polyCoeff, polyCoeff]
          change _ + _ + polyCoeff (polyAdd (ps.map (fun s => (t2.1 * s.1, monomMul t2.2 s.2))) (polyMul bs ps)) m2 = _
          rw [polyCoeff_add]
          have hmon : (monomMul t1.2 t2.2).1 = (monomMul t2.2 t1.2).1 := by
            funext i; simp only [monomMul]; omega
          rw [hmon, hm12, Int.mul_comm t1.1 t2.1]
          omega
    rw [polyMul_add_right_coeff, polyNeg_eq_smul, polyMul_smul_right_coeff, polyMul_smul_right_coeff]
    rw [polyMul_add_right_coeff, polyNeg_eq_smul, polyMul_smul_right_coeff, polyMul_smul_right_coeff]
    have hswap1 := hmul_comm (polySmul (monomEval D (varMonom D.n idx)) (bezoutT D)) [(1, e')]
      ⟨r.1, hcomm_nat.symm ▸ r.2⟩ r rfl
    have hswap2 := hmul_comm (polySmul (monomEval D (varMonom D.n idx)) (bezoutT D)) (bezoutTPow D k)
      ⟨r.1, hcomm_nat.symm ▸ r.2⟩ r rfl
    rw [hswap1, hswap2]
    rw [polyMul_smul_right_coeff, polyMul_smul_right_coeff]
    have hsingle : polyCoeff (polyMul [(1, e')] [(1, varMonom D.n idx)]) r =
        polyCoeff [(1, monomMul e' (varMonom D.n idx))] r := by
      simp [polyMul, polyCoeff]
    rw [hsingle, monomEval_mul, bezoutTPow]
    have hmul_assoc_int :
        monomEval D e' * monomEval D (varMonom D.n idx) * polyCoeff (polyMul (bezoutTPow D k) (bezoutT D)) r =
        monomEval D e' * (monomEval D (varMonom D.n idx) * polyCoeff (polyMul (bezoutTPow D k) (bezoutT D)) r) :=
      Int.mul_assoc _ _ _
    rw [hmul_assoc_int]
    omega

private theorem poly_sub_T_inLin (D : ToricQuotientData) (k : Nat) (P : HomPoly D.n k) :
    InLinearIdeal D k (polyAdd P (polyNeg (polySmul (srEval D P) (bezoutTPow D k)))) := by
  induction P with
  | nil =>
    apply InLinearIdeal.zero_poly
    intro e
    rw [polyCoeff_add, polyCoeff_neg, polyCoeff_smul]
    simp [srEval, polyCoeff]
  | cons t rest ih =>
    have h1 := InLinearIdeal.smul t.1 (monom_sub_T_inLin D k t.2)
    have h2 := InLinearIdeal.add h1 ih
    apply InLinearIdeal.congr _ h2
    intro e
    simp only [polyCoeff_add, polyCoeff_neg, polyCoeff_smul, srEval, Int.add_mul, Int.mul_add, Int.mul_neg]
    have hhead : polyCoeff (t :: rest) e = t.1 * polyCoeff [(1, t.2)] e + polyCoeff rest e := by
      simp only [polyCoeff, Int.add_zero]
      split <;> simp
    rw [hhead, Int.mul_assoc]
    omega

private theorem inLinearIdeal_of_srEval_zero (D : ToricQuotientData) {k : Nat}
    {P : HomPoly D.n k} (h : srEval D P = 0) : InLinearIdeal D k P := by
  have h1 := poly_sub_T_inLin D k P
  rw [h] at h1
  apply InLinearIdeal.congr _ h1
  intro e
  simp only [polyCoeff_add, polyCoeff_neg, polyCoeff_smul, Int.zero_mul]
  omega

private theorem inDanilovIdeal_of_dvd (D : ToricQuotientData) {k : Nat} (hk : D.n ≤ k)
    {P : HomPoly D.n k} (hdvd : (prodWeights D : Int) ∣ srEval D P) :
    InDanilovIdeal D k P := by
  rcases hdvd with ⟨q, hq⟩
  have hlin1 : InDanilovIdeal D k (polyAdd P (polyNeg (polySmul (srEval D P) (bezoutTPow D k)))) :=
    InDanilovIdeal.of_lin (poly_sub_T_inLin D k P)
  have hsr_lin : InLinearIdeal D D.n
      (polyAdd [(1, srMonom D.n)] (polyNeg (polySmul (prodWeights D : Int) (bezoutTPow D D.n)))) := by
    rw [← monomEval_sr D]
    exact monom_sub_T_inLin D D.n (srMonom D.n)
  let d := k - D.n
  have hdk : d + D.n = k := Nat.sub_add_cancel hk
  have hsr_mul_lin : InLinearIdeal D (d + D.n)
      (polyMul (polySmul q (bezoutTPow D d))
        (polyAdd [(1, srMonom D.n)] (polyNeg (polySmul (prodWeights D : Int) (bezoutTPow D D.n))))) :=
    inLinearIdeal_mul_left D (polySmul q (bezoutTPow D d)) hsr_lin
  have hsr_gen : InDanilovIdeal D (d + D.n) (polyMul (polySmul q (bezoutTPow D d)) [(1, srMonom D.n)]) :=
    InDanilovIdeal.sr_gen (polySmul q (bezoutTPow D d))
  have hcomb : InDanilovIdeal D (d + D.n)
      (polyAdd (polyMul (polySmul q (bezoutTPow D d)) [(1, srMonom D.n)])
        (polyNeg (polyMul (polySmul q (bezoutTPow D d))
          (polyAdd [(1, srMonom D.n)] (polyNeg (polySmul (prodWeights D : Int) (bezoutTPow D D.n))))))) := by
    have hneg_lin : InDanilovIdeal D (d + D.n)
        (polySmul (-1) (polyMul (polySmul q (bezoutTPow D d))
          (polyAdd [(1, srMonom D.n)] (polyNeg (polySmul (prodWeights D : Int) (bezoutTPow D D.n)))))) :=
      InDanilovIdeal.smul (-1) (InDanilovIdeal.of_lin hsr_mul_lin)
    have hneg_eq : InDanilovIdeal D (d + D.n)
        (polyNeg (polyMul (polySmul q (bezoutTPow D d))
          (polyAdd [(1, srMonom D.n)] (polyNeg (polySmul (prodWeights D : Int) (bezoutTPow D D.n)))))) := by
      apply InDanilovIdeal.congr _ hneg_lin
      intro e; simp only [polyCoeff_add, polyCoeff_neg, polyCoeff_smul]; omega
    exact InDanilovIdeal.add hsr_gen hneg_eq
  have hcomb_k := inDanilovIdeal_cast D hdk hcomb
  have hT_split : srEval D (polyAdd (polySmul (srEval D P) (bezoutTPow D k))
      (polyNeg (hdk ▸ polyMul (polySmul q (bezoutTPow D d))
        (polySmul (prodWeights D : Int) (bezoutTPow D D.n))))) = 0 := by
    rw [srEval_add, srEval_neg, srEval_smul, srEval_bezoutTPow, Int.mul_one]
    have hcast : ∀ {a b : Nat} (h : a = b) (X : HomPoly D.n a), srEval D (h ▸ X) = srEval D X := by
      intro a b h X; subst h; rfl
    rw [hcast, srEval_mul, srEval_smul, srEval_smul, srEval_bezoutTPow, srEval_bezoutTPow,
      Int.mul_one, Int.mul_one, hq, Int.mul_comm q]
    omega
  have hT_diff : InDanilovIdeal D k
      (polyAdd (polySmul (srEval D P) (bezoutTPow D k))
        (polyNeg (hdk ▸ polyMul (polySmul q (bezoutTPow D d))
          (polySmul (prodWeights D : Int) (bezoutTPow D D.n))))) :=
    InDanilovIdeal.of_lin (inLinearIdeal_of_srEval_zero D hT_split)
  apply InDanilovIdeal.congr _ (InDanilovIdeal.add (InDanilovIdeal.add hlin1 hT_diff) hcomb_k)
  intro e
  rw [polyCoeff_add, polyCoeff_neg, polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_neg,
    polyCoeff_add, polyCoeff_neg, polyMul_cast_coeff, polyMul_cast_coeff]
  rw [polyCoeff_add, polyCoeff_neg, polyMul_add_right_coeff]
  rw [polyNeg_eq_smul (polySmul (prodWeights D : Int) (bezoutTPow D D.n)),
    polyMul_smul_right_coeff, polyMul_smul_right_coeff, polyMul_smul_right_coeff]
  omega

private theorem part2_danilov (D : ToricQuotientData) :
    (∀ (k : Nat), k < D.n →
      (∃ e : DanilovGroup D k ≃ Int,
        ∀ P : HomPoly D.n k, e (Quot.mk (DanilovRel D k) P) = srEval D P) ∧
      (∀ (m : Nat), 0 < m → ∀ (P : HomPoly D.n k),
        InDanilovIdeal D k (polySmul (m : Int) P) → InDanilovIdeal D k P)) ∧
    (∀ (k : Nat), D.n ≤ k →
      ∃ e : DanilovGroup D k ≃ Fin (prodWeights D),
        ∀ P : HomPoly D.n k,
          ((e (Quot.mk (DanilovRel D k) P)).1 : Int) =
            srEval D P % (prodWeights D : Int)) := by
  constructor
  · intro k hk
    constructor
    · have hcompat : ∀ P Q : HomPoly D.n k, DanilovRel D k P Q → srEval D P = srEval D Q := by
        intro P Q hrel
        have h0 := srEval_of_inDanilovIdeal_lt D hrel hk
        rw [srEval_add, srEval_neg] at h0
        omega
      let toF : DanilovGroup D k → Int := Quot.lift (srEval D) hcompat
      let invF : Int → DanilovGroup D k := fun r => Quot.mk (DanilovRel D k) (polySmul r (bezoutTPow D k))
      refine ⟨⟨toF, invF, ?_, ?_⟩, fun _ => rfl⟩
      · intro x
        induction x using Quot.ind with
        | _ P =>
          apply Quot.sound
          change InDanilovIdeal D k (polyAdd (polySmul (srEval D P) (bezoutTPow D k)) (polyNeg P))
          apply InDanilovIdeal.of_lin
          apply inLinearIdeal_of_srEval_zero
          rw [srEval_add, srEval_smul, srEval_bezoutTPow, srEval_neg]
          omega
      · intro r
        change srEval D (polySmul r (bezoutTPow D k)) = r
        rw [srEval_smul, srEval_bezoutTPow, Int.mul_one]
    · intro m hm P hP
      have h0 := srEval_of_inDanilovIdeal_lt D hP hk
      rw [srEval_smul] at h0
      have hm_ne : (m : Int) ≠ 0 := by omega
      have hsr : srEval D P = 0 := by
        rcases Int.mul_eq_zero.mp h0 with h1 | h2
        · exact absurd h1 hm_ne
        · exact h2
      exact InDanilovIdeal.of_lin (inLinearIdeal_of_srEval_zero D hsr)
  · intro k hk
    have hpw_pos : 0 < prodWeights D := finNatProd_pos D.a D.ha_pos
    let modVal : HomPoly D.n k → Fin (prodWeights D) := fun P =>
      ⟨(srEval D P % (prodWeights D : Int)).toNat, by
        have h1 : 0 ≤ srEval D P % (prodWeights D : Int) := Int.emod_nonneg _ (by omega)
        have h2 : srEval D P % (prodWeights D : Int) < (prodWeights D : Int) :=
          Int.emod_lt_of_pos _ (by omega)
        omega⟩
    have hcompat : ∀ P Q : HomPoly D.n k, DanilovRel D k P Q → modVal P = modVal Q := by
      intro P Q hrel
      have hdvd := srEval_of_inDanilovIdeal_dvd D hrel
      rw [srEval_add, srEval_neg] at hdvd
      rcases hdvd with ⟨q, hq⟩
      have heq : srEval D P = srEval D Q + (prodWeights D : Int) * q := by omega
      apply Fin.ext
      dsimp only [modVal]
      rw [heq, Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]
    let toF : DanilovGroup D k → Fin (prodWeights D) := Quot.lift modVal hcompat
    let invF : Fin (prodWeights D) → DanilovGroup D k :=
      fun r => Quot.mk (DanilovRel D k) (polySmul (r.1 : Int) (bezoutTPow D k))
    refine ⟨⟨toF, invF, ?_, ?_⟩, ?_⟩
    · intro x
      induction x using Quot.ind with
      | _ P =>
        apply Quot.sound
        apply inDanilovIdeal_of_dvd D hk
        rw [srEval_add, srEval_smul, srEval_bezoutTPow, Int.mul_one, srEval_neg]
        have h1 : 0 ≤ srEval D P % (prodWeights D : Int) := Int.emod_nonneg _ (by omega)
        have hto : ((modVal P).1 : Int) = srEval D P % (prodWeights D : Int) := by
          dsimp only [modVal]; exact Int.toNat_of_nonneg h1
        rw [hto]
        refine ⟨-(srEval D P / (prodWeights D : Int)), ?_⟩
        have hdm := Int.mul_ediv_add_emod (srEval D P) (prodWeights D : Int)
        rw [Int.mul_neg]
        omega
    · intro r
      apply Fin.ext
      dsimp only [toF, invF, modVal]
      rw [srEval_smul, srEval_bezoutTPow, Int.mul_one]
      have hr_lt : (r.1 : Int) < (prodWeights D : Int) := Int.ofNat_lt.mpr r.2
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hr_lt]
      exact Int.toNat_natCast r.1
    · intro P
      dsimp only [toF, modVal]
      have h1 : 0 ≤ srEval D P % (prodWeights D : Int) := Int.emod_nonneg _ (by omega)
      exact Int.toNat_of_nonneg h1

private theorem part2_witness3 :
    ∃ P : HomPoly witnessData3.n witnessData3.n,
      ¬ InDanilovIdeal witnessData3 witnessData3.n P ∧
      InDanilovIdeal witnessData3 witnessData3.n (polySmul 2 P) := by
  refine ⟨bezoutTPow witnessData3 witnessData3.n, ?_, ?_⟩
  · intro h
    have hdvd := srEval_of_inDanilovIdeal_dvd witnessData3 h
    rw [srEval_bezoutTPow] at hdvd
    have hpw : prodWeights witnessData3 = 2 := by decide
    rw [hpw] at hdvd
    rcases hdvd with ⟨q, hq⟩
    omega
  · apply inDanilovIdeal_of_dvd witnessData3 (Nat.le_refl _)
    rw [srEval_smul, srEval_bezoutTPow, Int.mul_one]
    have hpw : prodWeights witnessData3 = 2 := by decide
    rw [hpw]
    exact ⟨1, by omega⟩

/-!
## Section 4: Part 3 — Kawasaki Integral Cohomology Ring H^{2*}(P(a), Z)
-/

private theorem foldl_lcm_dvd_right (l : List (List (Fin n))) (a : Fin n → Nat) (acc : Nat)
    (s : List (Fin n)) (hs : s ∈ l) :
    subsetWeightProd a s ∣ l.foldl (fun x t => Nat.lcm x (subsetWeightProd a t)) acc := by
  induction l generalizing acc with
  | nil => cases hs
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hs with rfl | hmem
    · have h1 : subsetWeightProd a s ∣ Nat.lcm acc (subsetWeightProd a s) := Nat.dvd_lcm_right _ _
      have h2 : ∀ (ls : List (List (Fin n))) (b : Nat),
          b ∣ ls.foldl (fun y t => Nat.lcm y (subsetWeightProd a t)) b := by
        intro ls
        induction ls with
        | nil => intro b; exact Nat.dvd_refl b
        | cons y ys ihy =>
          intro b
          simp only [List.foldl_cons]
          exact Nat.dvd_trans (Nat.dvd_lcm_left b (subsetWeightProd a y)) (ihy _)
      exact Nat.dvd_trans h1 (h2 xs _)
    · exact ih _ hmem

private theorem foldl_lcm_dvd_of_all {n : Nat} (l : List (List (Fin n))) (a : Fin n → Nat)
    (acc M : Nat) (hacc : acc ∣ M) (hall : ∀ s ∈ l, subsetWeightProd a s ∣ M) :
    l.foldl (fun x t => Nat.lcm x (subsetWeightProd a t)) acc ∣ M := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.lcm_dvd hacc (hall x (List.mem_cons_self ..))
    · intro s hs; exact hall s (List.mem_cons_of_mem x hs)

private theorem foldl_lcm_pos {n : Nat} (l : List (List (Fin n))) (a : Fin n → Nat)
    (acc : Nat) (hacc : 0 < acc) (hall : ∀ s ∈ l, 0 < subsetWeightProd a s) :
    0 < l.foldl (fun x t => Nat.lcm x (subsetWeightProd a t)) acc := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · have hx := hall x (List.mem_cons_self ..)
      have hprod : 0 < acc * subsetWeightProd a x := Nat.mul_pos hacc hx
      have hgcd_pos : 0 < Nat.gcd acc (subsetWeightProd a x) := Nat.gcd_pos_of_pos_left _ hacc
      have hmul := Nat.gcd_mul_lcm acc (subsetWeightProd a x)
      refine Decidable.byContradiction fun h0 => ?_
      have hl0 : Nat.lcm acc (subsetWeightProd a x) = 0 := by omega
      rw [hl0, Nat.mul_zero] at hmul
      omega
    · intro s hs; exact hall s (List.mem_cons_of_mem x hs)

private theorem subsetWeightProd_pos {n : Nat} (a : Fin n → Nat) (ha : ∀ i, 0 < a i)
    (s : List (Fin n)) : 0 < subsetWeightProd a s := by
  have hgen : ∀ (l : List (Fin n)) (acc : Nat), 0 < acc → 0 < l.foldl (fun x i => x * a i) acc := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons x xs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih (acc * a x) (Nat.mul_pos hacc (ha x))
  exact hgen s 1 Nat.zero_lt_one

private theorem subsetWeightProd_append {n : Nat} (a : Fin n → Nat) (s1 s2 : List (Fin n)) :
    subsetWeightProd a (s1 ++ s2) = subsetWeightProd a s1 * subsetWeightProd a s2 := by
  have hgen : ∀ (l : List (Fin n)) (acc : Nat),
      l.foldl (fun x i => x * a i) acc = acc * l.foldl (fun x i => x * a i) 1 := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, Nat.one_mul]
      rw [ih (acc * a x), ih (a x), Nat.mul_assoc]
  unfold subsetWeightProd
  rw [List.foldl_append, hgen s2]

private theorem mem_subsetsOfSize_iff {n k : Nat} (s : List (Fin n)) :
    s ∈ subsetsOfSize n k ↔ s.length = k ∧ s.Pairwise (fun x y => y.1 < x.1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      simp only [subsetsOfSize, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    | succ k =>
      simp only [subsetsOfSize, List.not_mem_nil, false_iff]
      rintro ⟨hlen, _⟩
      cases s with
      | nil => simp at hlen
      | cons x _ => exact Fin.elim0 x
  | succ n ih =>
    cases k with
    | zero =>
      simp only [subsetsOfSize, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    | succ k =>
      simp only [subsetsOfSize, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · rcases (ih t).mp ht with ⟨hlen, hpw⟩
          refine ⟨by simp [hlen], ?_⟩
          exact List.pairwise_map.mpr (hpw.imp fun h => h)
        · rcases (ih t).mp ht with ⟨hlen, hpw⟩
          refine ⟨by simp [hlen], List.pairwise_cons.mpr ⟨?_, List.pairwise_map.mpr (hpw.imp fun h => h)⟩⟩
          intro y hy
          rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
          exact z.2
      · rintro ⟨hlen, hpw⟩
        cases s with
        | nil => simp at hlen
        | cons x xs =>
          rw [List.pairwise_cons] at hpw
          by_cases hx : x = Fin.last n
          · subst hx
            right
            have hall_lt : ∀ y ∈ xs, y.1 < n := fun y hy => hpw.1 y hy
            have hex_t : ∀ (l : List (Fin (n + 1))), (∀ y ∈ l, y.1 < n) →
                ∃ t : List (Fin n), t.map Fin.castSucc = l := by
              intro l hl
              induction l with
              | nil => exact ⟨[], rfl⟩
              | cons y ys ihl =>
                rcases ihl (fun z hz => hl z (List.mem_cons_of_mem y hz)) with ⟨t, ht⟩
                refine ⟨⟨y.1, hl y (List.mem_cons_self ..)⟩ :: t, ?_⟩
                simp only [List.map_cons, ht]
                congr 1
            rcases hex_t xs hall_lt with ⟨t, ht⟩
            refine ⟨t, (ih t).mpr ⟨?_, ?_⟩, by rw [ht]⟩
            · have := congrArg List.length ht; simp only [List.length_map] at this; simp only [List.length_cons] at hlen; omega
            · rw [← ht] at hpw
              exact List.pairwise_map.mp hpw.2
          · left
            have hx_lt : x.1 < n := by
              have h1 := x.2
              have h2 : x.1 ≠ n := fun heq => hx (Fin.ext heq)
              omega
            have hall_lt : ∀ y ∈ x :: xs, y.1 < n := by
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hmem
              · exact hx_lt
              · have := hpw.1 y hmem; omega
            have hex_t : ∀ (l : List (Fin (n + 1))), (∀ y ∈ l, y.1 < n) →
                ∃ t : List (Fin n), t.map Fin.castSucc = l := by
              intro l hl
              induction l with
              | nil => exact ⟨[], rfl⟩
              | cons y ys ihl =>
                rcases ihl (fun z hz => hl z (List.mem_cons_of_mem y hz)) with ⟨t, ht⟩
                refine ⟨⟨y.1, hl y (List.mem_cons_self ..)⟩ :: t, ?_⟩
                simp only [List.map_cons, ht]
                congr 1
            rcases hex_t (x :: xs) hall_lt with ⟨t, ht⟩
            refine ⟨t, (ih t).mpr ⟨?_, ?_⟩, ht⟩
            · have := congrArg List.length ht; simp only [List.length_map] at this; omega
            · have hpw_all : (x :: xs).Pairwise (fun a b => b.1 < a.1) := List.pairwise_cons.mpr hpw
              rw [← ht] at hpw_all
              exact List.pairwise_map.mp hpw_all

private theorem pairwise_take {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) (j : Nat) :
    (l.take j).Pairwise R := by
  induction l generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.pairwise_cons] at h
      simp only [List.take_succ_cons, List.pairwise_cons]
      exact ⟨fun y hy => h.1 y (List.mem_of_mem_take hy), ih h.2 j⟩

private theorem pairwise_drop {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) (j : Nat) :
    (l.drop j).Pairwise R := by
  induction l generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => exact h
    | succ j =>
      rw [List.pairwise_cons] at h
      simp only [List.drop_succ_cons]
      exact ih h.2 j

private theorem kawasakiL_dvd_mul (n : Nat) (a : Fin n → Nat) (j k : Nat) :
    kawasakiL n a (j + k) ∣ kawasakiL n a j * kawasakiL n a k := by
  unfold kawasakiL
  apply foldl_lcm_dvd_of_all
  · exact Nat.one_dvd _
  · intro s hs
    rcases (mem_subsetsOfSize_iff s).mp hs with ⟨hlen, hpw⟩
    have hsplit : s = s.take j ++ s.drop j := (List.take_append_drop j s).symm
    have h1 : s.take j ∈ subsetsOfSize n j :=
      (mem_subsetsOfSize_iff _).mpr ⟨by rw [List.length_take, hlen]; omega, pairwise_take hpw j⟩
    have h2 : s.drop j ∈ subsetsOfSize n k :=
      (mem_subsetsOfSize_iff _).mpr ⟨by rw [List.length_drop, hlen]; omega, pairwise_drop hpw j⟩
    rw [hsplit, subsetWeightProd_append]
    exact Nat.mul_dvd_mul (foldl_lcm_dvd_right _ a 1 _ h1) (foldl_lcm_dvd_right _ a 1 _ h2)

private theorem kawasakiL_zero (n : Nat) (a : Fin n → Nat) : kawasakiL n a 0 = 1 := by
  cases n <;> simp [kawasakiL, subsetsOfSize, subsetWeightProd]

private theorem kawasakiToPoly_mul (D : ToricQuotientData) (f g : Fin D.n → Int) :
    kawasakiToPoly D.n D.a (kawasakiMul D.n D.a f g) =
      truncPolyMul (kawasakiToPoly D.n D.a f) (kawasakiToPoly D.n D.a g) := by
  funext m
  simp only [kawasakiToPoly, kawasakiMul, truncPolyMul]
  rw [← finSum_smul]
  apply finSum_congr
  intro j
  by_cases hj : j.1 ≤ m.1
  · simp only [hj, ↓reduceDIte]
    have hdvd : kawasakiL D.n D.a m.1 ∣ kawasakiL D.n D.a j.1 * kawasakiL D.n D.a (m.1 - j.1) := by
      have h := kawasakiL_dvd_mul D.n D.a j.1 (m.1 - j.1)
      have hadd : j.1 + (m.1 - j.1) = m.1 := Nat.add_sub_of_le hj
      rw [hadd] at h
      exact h
    have hmul_nat : kawasakiL D.n D.a m.1 *
        (kawasakiL D.n D.a j.1 * kawasakiL D.n D.a (m.1 - j.1) / kawasakiL D.n D.a m.1) =
        kawasakiL D.n D.a j.1 * kawasakiL D.n D.a (m.1 - j.1) :=
      Nat.mul_div_cancel' hdvd
    have hmul_int : (kawasakiL D.n D.a m.1 : Int) *
        ((kawasakiL D.n D.a j.1 * kawasakiL D.n D.a (m.1 - j.1) / kawasakiL D.n D.a m.1 : Nat) : Int) =
        (kawasakiL D.n D.a j.1 : Int) * (kawasakiL D.n D.a (m.1 - j.1) : Int) := by
      exact_mod_cast hmul_nat
    rw [← Int.mul_assoc, ← Int.mul_assoc, hmul_int]
    rw [Int.mul_assoc (kawasakiL D.n D.a j.1 : Int), Int.mul_comm (kawasakiL D.n D.a (m.1 - j.1) : Int) (f j),
      ← Int.mul_assoc (kawasakiL D.n D.a j.1 : Int), Int.mul_assoc]
  · simp [hj]

private theorem truncPolyMul_comm {n : Nat} (f g : Fin n → Int) :
    truncPolyMul f g = truncPolyMul g f := by
  funext m
  simp only [truncPolyMul]
  have hbij : ∀ (r : Nat) (h : r < n) (u v : Fin n → Int),
      finSum (fun j : Fin n => if hj : j.1 ≤ r then u j * v ⟨r - j.1, by omega⟩ else 0) =
      finSum (fun j : Fin n => if hj : j.1 ≤ r then v j * u ⟨r - j.1, by omega⟩ else 0) := by
    intro r hr u v
    -- Prove by double-sum / single-term reindexing via finSum_swap!
    have h1 : finSum (fun j : Fin n => if hj : j.1 ≤ r then u j * v ⟨r - j.1, by omega⟩ else 0) =
        finSum (fun j : Fin n => finSum (fun k : Fin n => if j.1 + k.1 = r then u j * v k else 0)) := by
      apply finSum_congr; intro j
      by_cases hj : j.1 ≤ r
      · simp only [hj, ↓reduceDIte]
        have hidx : (fun k : Fin n => if j.1 + k.1 = r then u j * v k else 0) =
            fun k : Fin n => if k = ⟨r - j.1, by omega⟩ then u j * v ⟨r - j.1, by omega⟩ else 0 := by
          funext k
          by_cases hk : k = ⟨r - j.1, by omega⟩
          · subst hk; simp only [↓reduceIte]; have : j.1 + (r - j.1) = r := by omega
            simp [this]
          · have hne : j.1 + k.1 ≠ r := by
              intro heq; apply hk; exact Fin.ext (by dsimp only; omega)
            simp [hk, hne]
        rw [hidx, finSum_single]
      · simp only [hj, ↓reduceDIte]
        symm
        rw [finSum_congr (g := fun _ => 0) (fun k => by
          have hne : j.1 + k.1 ≠ r := by omega
          simp [hne])]
        exact finSum_zero
    have h2 : finSum (fun j : Fin n => if hj : j.1 ≤ r then v j * u ⟨r - j.1, by omega⟩ else 0) =
        finSum (fun k : Fin n => finSum (fun j : Fin n => if k.1 + j.1 = r then v k * u j else 0)) := by
      apply finSum_congr; intro k
      by_cases hk : k.1 ≤ r
      · simp only [hk, ↓reduceDIte]
        have hidx : (fun j : Fin n => if k.1 + j.1 = r then v k * u j else 0) =
            fun j : Fin n => if j = ⟨r - k.1, by omega⟩ then v k * u ⟨r - k.1, by omega⟩ else 0 := by
          funext j
          by_cases hj : j = ⟨r - k.1, by omega⟩
          · subst hj; simp only [↓reduceIte]; have : k.1 + (r - k.1) = r := by omega
            simp [this]
          · have hne : k.1 + j.1 ≠ r := by
              intro heq; apply hj; exact Fin.ext (by dsimp only; omega)
            simp [hj, hne]
        rw [hidx, finSum_single]
      · simp only [hk, ↓reduceDIte]
        symm
        rw [finSum_congr (g := fun _ => 0) (fun j => by
          have hne : k.1 + j.1 ≠ r := by omega
          simp [hne])]
        exact finSum_zero
    rw [h1, h2, finSum_swap]
    apply finSum_congr; intro k
    apply finSum_congr; intro j
    have hiff : j.1 + k.1 = r ↔ k.1 + j.1 = r := by omega
    simp only [hiff, Int.mul_comm (u j) (v k)]
  exact hbij m.1 m.2 f g

private theorem truncPolyMul_assoc {n : Nat} (f g h : Fin n → Int) :
    truncPolyMul (truncPolyMul f g) h = truncPolyMul f (truncPolyMul g h) := by
  funext m
  have htriple_l : truncPolyMul (truncPolyMul f g) h m =
      finSum (fun a : Fin n => finSum (fun b : Fin n => finSum (fun c : Fin n =>
        if a.1 + b.1 + c.1 = m.1 then f a * g b * h c else 0))) := by
    simp only [truncPolyMul]
    have hstep1 : finSum (fun s : Fin n => if hs : s.1 ≤ m.1 then
        finSum (fun a : Fin n => if ha : a.1 ≤ s.1 then f a * g ⟨s.1 - a.1, by omega⟩ else 0) *
          h ⟨m.1 - s.1, by omega⟩ else 0) =
        finSum (fun s : Fin n => finSum (fun a : Fin n =>
          if hs : s.1 ≤ m.1 then
            if ha : a.1 ≤ s.1 then f a * g ⟨s.1 - a.1, by omega⟩ * h ⟨m.1 - s.1, by omega⟩ else 0
          else 0)) := by
      apply finSum_congr; intro s
      by_cases hs : s.1 ≤ m.1
      · simp only [hs, ↓reduceDIte, ← finSum_smul_right]
        apply finSum_congr; intro a
        by_cases ha : a.1 ≤ s.1 <;> simp [ha]
      · simp only [hs, ↓reduceDIte]
        symm; exact finSum_zero
    rw [hstep1, finSum_swap]
    apply finSum_congr; intro a
    have hstep2 : finSum (fun s : Fin n => if hs : s.1 ≤ m.1 then
        if ha : a.1 ≤ s.1 then f a * g ⟨s.1 - a.1, by omega⟩ * h ⟨m.1 - s.1, by omega⟩ else 0
        else 0) =
        finSum (fun s : Fin n => finSum (fun b : Fin n => finSum (fun c : Fin n =>
          if a.1 + b.1 = s.1 ∧ s.1 + c.1 = m.1 then f a * g b * h c else 0))) := by
      apply finSum_congr; intro s
      by_cases hs : s.1 ≤ m.1
      · by_cases ha : a.1 ≤ s.1
        · simp only [hs, ha, ↓reduceDIte]
          have hb_eq : (fun b : Fin n => finSum (fun c : Fin n =>
              if a.1 + b.1 = s.1 ∧ s.1 + c.1 = m.1 then f a * g b * h c else 0)) =
              fun b : Fin n => if b = ⟨s.1 - a.1, by omega⟩ then
                f a * g ⟨s.1 - a.1, by omega⟩ * h ⟨m.1 - s.1, by omega⟩ else 0 := by
            funext b
            by_cases hb : b = ⟨s.1 - a.1, by omega⟩
            · subst hb
              simp only [↓reduceIte]
              have hc_eq : (fun c : Fin n => if a.1 + (s.1 - a.1) = s.1 ∧ s.1 + c.1 = m.1 then
                  f a * g ⟨s.1 - a.1, by omega⟩ * h c else 0) =
                  fun c : Fin n => if c = ⟨m.1 - s.1, by omega⟩ then
                    f a * g ⟨s.1 - a.1, by omega⟩ * h ⟨m.1 - s.1, by omega⟩ else 0 := by
                funext c
                by_cases hc : c = ⟨m.1 - s.1, by omega⟩
                · subst hc
                  have hcond : a.1 + (s.1 - a.1) = s.1 ∧ s.1 + (m.1 - s.1) = m.1 := by omega
                  simp [hcond]
                · have hne : ¬ (a.1 + (s.1 - a.1) = s.1 ∧ s.1 + c.1 = m.1) := by
                    intro h1; apply hc; exact Fin.ext (by dsimp only; omega)
                  simp [hc, hne]
              rw [hc_eq, finSum_single]
            · simp only [hb, ↓reduceIte]
              rw [finSum_congr (g := fun _ => 0) (fun c => by
                have hne : ¬ (a.1 + b.1 = s.1 ∧ s.1 + c.1 = m.1) := by
                  intro h1; apply hb; exact Fin.ext (by dsimp only; omega)
                simp [hne])]
              exact finSum_zero
          rw [hb_eq, finSum_single]
        · simp only [hs, ha, ↓reduceDIte]
          symm
          rw [finSum_congr (g := fun _ => 0) (fun b => by
            rw [finSum_congr (g := fun _ => 0) (fun c => by
              have hne : ¬ (a.1 + b.1 = s.1 ∧ s.1 + c.1 = m.1) := by omega
              simp [hne])]
            exact finSum_zero)]
          exact finSum_zero
      · simp only [hs, ↓reduceDIte]
        symm
        rw [finSum_congr (g := fun _ => 0) (fun b => by
          rw [finSum_congr (g := fun _ => 0) (fun c => by
            have hne : ¬ (a.1 + b.1 = s.1 ∧ s.1 + c.1 = m.1) := by omega
            simp [hne])]
          exact finSum_zero)]
        exact finSum_zero
    rw [hstep2, finSum_swap]
    apply finSum_congr; intro b
    rw [finSum_swap]
    apply finSum_congr; intro c
    by_cases hcond : a.1 + b.1 + c.1 = m.1
    · simp only [hcond, ↓reduceIte]
      have hs_eq : (fun s : Fin n => if a.1 + b.1 = s.1 ∧ s.1 + c.1 = m.1 then f a * g b * h c else 0) =
          fun s : Fin n => if s = ⟨a.1 + b.1, by omega⟩ then f a * g b * h c else 0 := by
        funext s
        by_cases hs : s = ⟨a.1 + b.1, by omega⟩
        · subst hs; have : a.1 + b.1 = a.1 + b.1 ∧ a.1 + b.1 + c.1 = m.1 := by omega
          simp [this]
        · have hne : ¬ (a.1 + b.1 = s.1 ∧ s.1 + c.1 = m.1) := by
            intro h1; apply hs; exact Fin.ext (by dsimp only; omega)
          simp [hs, hne]
      rw [hs_eq, finSum_single]
    · simp only [hcond, ↓reduceIte]
      rw [finSum_congr (g := fun _ => 0) (fun s => by
        have hne : ¬ (a.1 + b.1 = s.1 ∧ s.1 + c.1 = m.1) := by omega
        simp [hne])]
      exact finSum_zero
  have htriple_r : truncPolyMul f (truncPolyMul g h) m =
      finSum (fun a : Fin n => finSum (fun b : Fin n => finSum (fun c : Fin n =>
        if a.1 + b.1 + c.1 = m.1 then f a * g b * h c else 0))) := by
    simp only [truncPolyMul]
    apply finSum_congr; intro a
    by_cases ha : a.1 ≤ m.1
    · simp only [ha, ↓reduceDIte, ← finSum_smul]
      apply finSum_congr; intro b
      by_cases hb : b.1 ≤ m.1 - a.1
      · simp only [hb, ↓reduceDIte]
        have hc_eq : (fun c : Fin n => if a.1 + b.1 + c.1 = m.1 then f a * g b * h c else 0) =
            fun c : Fin n => if c = ⟨m.1 - a.1 - b.1, by omega⟩ then
              f a * (g b * h ⟨m.1 - a.1 - b.1, by omega⟩) else 0 := by
          funext c
          by_cases hc : c = ⟨m.1 - a.1 - b.1, by omega⟩
          · subst hc
            have hcond : a.1 + b.1 + (m.1 - a.1 - b.1) = m.1 := by omega
            simp [hcond, Int.mul_assoc]
          · have hne : a.1 + b.1 + c.1 ≠ m.1 := by
              intro h1; apply hc; exact Fin.ext (by dsimp only; omega)
            simp [hc, hne]
        rw [hc_eq, finSum_single]
      · simp only [hb, ↓reduceDIte, Int.mul_zero]
        symm
        rw [finSum_congr (g := fun _ => 0) (fun c => by
          have hne : a.1 + b.1 + c.1 ≠ m.1 := by omega
          simp [hne])]
        exact finSum_zero
    · simp only [ha, ↓reduceDIte]
      symm
      rw [finSum_congr (g := fun _ => 0) (fun b => by
        rw [finSum_congr (g := fun _ => 0) (fun c => by
          have hne : a.1 + b.1 + c.1 ≠ m.1 := by omega
          simp [hne])]
        exact finSum_zero)]
      exact finSum_zero
  rw [htriple_l, htriple_r]

private theorem truncPolyMul_one_left {n : Nat} (f : Fin n → Int) :
    truncPolyMul (kawasakiOne n) f = f := by
  funext m
  simp only [truncPolyMul, kawasakiOne]
  have h0 : (fun j : Fin n => if hj : j.1 ≤ m.1 then
      (if j.1 = 0 then (1 : Int) else 0) * f ⟨m.1 - j.1, by omega⟩ else 0) =
      fun j : Fin n => if j = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) m.2⟩ then f m else 0 := by
    funext j
    by_cases hj0 : j.1 = 0
    · have hjeq : j = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) m.2⟩ := Fin.ext hj0
      have hle : j.1 ≤ m.1 := by omega
      simp [hjeq]
    · have hjne : j ≠ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) m.2⟩ := fun h => hj0 (congrArg Fin.val h)
      by_cases hle : j.1 ≤ m.1 <;> simp [hle, hj0, hjne]
  rw [h0, finSum_single]

private theorem part3_kawasaki (D : ToricQuotientData) :
    (∀ k : Nat, k < D.n → 0 < kawasakiL D.n D.a k) ∧
    (∀ j k : Nat, j + k < D.n →
      kawasakiL D.n D.a (j + k) ∣ kawasakiL D.n D.a j * kawasakiL D.n D.a k) ∧
    (∀ f g : Fin D.n → Int, kawasakiMul D.n D.a f g = kawasakiMul D.n D.a g f) ∧
    (∀ f g h : Fin D.n → Int,
      kawasakiMul D.n D.a (kawasakiMul D.n D.a f g) h =
        kawasakiMul D.n D.a f (kawasakiMul D.n D.a g h)) ∧
    (∀ f : Fin D.n → Int, kawasakiMul D.n D.a (kawasakiOne D.n) f = f) ∧
    (∀ f g : Fin D.n → Int,
      kawasakiToPoly D.n D.a f = kawasakiToPoly D.n D.a g → f = g) ∧
    (∀ f g : Fin D.n → Int,
      kawasakiToPoly D.n D.a (kawasakiMul D.n D.a f g) =
        truncPolyMul (kawasakiToPoly D.n D.a f) (kawasakiToPoly D.n D.a g)) ∧
    ((∀ k : Nat, k < D.n → kawasakiL D.n D.a k = 1) ↔ (∀ i : Fin D.n, D.a i = 1)) := by
  have hpos : ∀ k : Nat, k < D.n → 0 < kawasakiL D.n D.a k := by
    intro k _
    unfold kawasakiL
    exact foldl_lcm_pos _ D.a 1 Nat.zero_lt_one (fun s _ => subsetWeightProd_pos D.a D.ha_pos s)
  have hinj : ∀ f g : Fin D.n → Int, kawasakiToPoly D.n D.a f = kawasakiToPoly D.n D.a g → f = g := by
    intro f g h
    funext k
    have hk := congrFun h k
    simp only [kawasakiToPoly] at hk
    have hl_ne : (kawasakiL D.n D.a k.1 : Int) ≠ 0 := by
      have := hpos k.1 k.2; omega
    exact Int.eq_of_mul_eq_mul_left hl_ne hk
  have hto_one : kawasakiToPoly D.n D.a (kawasakiOne D.n) = kawasakiOne D.n := by
    funext k
    simp only [kawasakiToPoly, kawasakiOne]
    by_cases hk : k.1 = 0
    · simp [hk, kawasakiL_zero]
    · simp [hk]
  refine ⟨hpos, fun j k _ => kawasakiL_dvd_mul D.n D.a j k, ?_, ?_, ?_, hinj, kawasakiToPoly_mul D, ?_⟩
  · intro f g
    apply hinj
    rw [kawasakiToPoly_mul, kawasakiToPoly_mul, truncPolyMul_comm]
  · intro f g h
    apply hinj
    rw [kawasakiToPoly_mul, kawasakiToPoly_mul, kawasakiToPoly_mul, kawasakiToPoly_mul,
      truncPolyMul_assoc]
  · intro f
    apply hinj
    rw [kawasakiToPoly_mul, hto_one, truncPolyMul_one_left]
  · constructor
    · intro hall i
      have h1 := hall 1 (by have := D.hn; omega)
      have hmem : [i] ∈ subsetsOfSize D.n 1 :=
        (mem_subsetsOfSize_iff [i]).mpr ⟨rfl, List.pairwise_singleton _ i⟩
      have hdvd : D.a i ∣ kawasakiL D.n D.a 1 := by
        have h := foldl_lcm_dvd_right (subsetsOfSize D.n 1) D.a 1 [i] hmem
        simpa [kawasakiL, subsetWeightProd] using h
      rw [h1] at hdvd
      exact Nat.eq_one_of_dvd_one hdvd
    · intro hall k _
      unfold kawasakiL
      have hdvd1 : (subsetsOfSize D.n k).foldl (fun acc s => Nat.lcm acc (subsetWeightProd D.a s)) 1 ∣ 1 := by
        apply foldl_lcm_dvd_of_all
        · exact Nat.dvd_refl 1
        · intro s _
          have hs1 : subsetWeightProd D.a s = 1 := by
            unfold subsetWeightProd
            have hgen : ∀ (l : List (Fin D.n)), l.foldl (fun acc i => acc * D.a i) 1 = 1 := by
              intro l
              induction l with
              | nil => rfl
              | cons x xs ih => simp only [List.foldl_cons, hall x, Nat.mul_one, ih]
            exact hgen s
          rw [hs1]
          exact Nat.dvd_refl 1
      exact Nat.eq_one_of_dvd_one hdvd1

private theorem part3_witness3 :
    kawasakiL witnessData3.n witnessData3.a 0 = 1 ∧
    kawasakiL witnessData3.n witnessData3.a 1 = 2 ∧
    kawasakiL witnessData3.n witnessData3.a 2 = 2 ∧
    kawasakiMul witnessData3.n witnessData3.a
      (fun k => if k.1 = 1 then 1 else 0) (fun k => if k.1 = 1 then 1 else 0) ⟨2, Nat.lt_succ_self 2⟩ = 2 := by
  decide

/-!
## Main Theorem Assembly
-/

theorem OMA.solution : type_of% @OMA.S_mo_314170.main :=
  ⟨part1_cone_and_smoothness, part2_danilov, part2_witness3, part3_kawasaki, part3_witness3⟩
