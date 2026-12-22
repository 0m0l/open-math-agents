import OMAStatements.S_mo_130570
import Mathlib

open OMA.S_mo_130570

namespace Gen

variable {r s : ℕ} {R : RootDatum r s} {S : ZVec r → Prop}

lemma isum (n : ℕ) (f : Fin n → ℤ) : intSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, ih, Fin.sum_univ_castSucc]; rfl

lemma dot (v : ZVec r) (k : Fin r) : zDot v (zBasis k) = v k := by
  simp [zDot, isum, zBasis]

lemma general (R : RootDatum r s) (S : ZVec r → Prop) :
    (∀ v, TensorWeightClosure R S v) ↔
      (∀ i, ∃ j, DynkinConnected R i j ∧ ∃ μ, S μ ∧ zDot μ (R.simpleCoroot j) ≠ 0) ∧
      GeneratesLattice (fun v => S v ∨ InRootLattice R v) := by
  constructor
  · intro h
    constructor
    · have aux : ∀ {v}, TensorWeightClosure R S v → ∀ i, zDot v (R.simpleCoroot i) ≠ 0 →
          ∃ j, DynkinConnected R i j ∧ ∃ μ, S μ ∧ zDot μ (R.simpleCoroot j) ≠ 0 := by
        intro v hv
        induction hv with
        | zero => simp [zDot, zZero, isum]
        | of hm => exact fun i hi => ⟨i, .refl i, _, hm, hi⟩
        | @add u v _ _ a b =>
          intro i hi
          by_cases hu : zDot u (R.simpleCoroot i) = 0
          · apply b i
            intro hv
            apply hi
            simpa [zDot, isum, zAdd, add_mul, Finset.sum_add_distrib] using
              congrArg₂ (· + ·) hu hv
          · exact a i hu
        | neg _ a =>
          intro i hi
          apply a i
          simpa [zDot, isum, zNeg] using hi
        | @root_of_nonorth u k _ hk a =>
          intro i hi
          obtain ⟨j, c, e⟩ := a k hk
          exact ⟨j, .step (mt (R.cartan_zero_symm i k).mp hi) c, e⟩
      exact fun i => aux (h (R.simpleRoot i)) i (by rw [R.cartan_diag]; decide)
    · intro v
      induction h v with
      | zero => exact .zero
      | of a => exact .of (.inl a)
      | add _ _ a b => exact .add a b
      | neg _ a => exact .neg a
      | @root_of_nonorth _ i _ _ _ => exact .of (.inr (.of ⟨i, rfl⟩))
  · rintro ⟨a, b⟩
    have root (i) : TensorWeightClosure R S (R.simpleRoot i) := by
      obtain ⟨j, c, μ, hm, hj⟩ := a i
      have hj' : TensorWeightClosure R S (R.simpleRoot j) := .root_of_nonorth (.of hm) hj
      clear hj
      induction c with
      | refl => exact hj'
      | @step i j k hij _ ih =>
        exact .root_of_nonorth (ih hj') (mt (R.cartan_zero_symm j i).mp hij)
    intro v
    induction b v with
    | zero => exact .zero
    | of hv =>
      rcases hv with hv | hv
      · exact .of hv
      induction hv with
      | zero => exact .zero
      | of h => obtain ⟨i, rfl⟩ := h; exact root i
      | add _ _ a b => exact .add a b
      | neg _ a => exact .neg a
    | add _ _ a b => exact .add a b
    | neg _ a => exact .neg a

lemma torus (r : ℕ) (S : ZVec r → Prop) :
    (∀ v, TorusRepGen S v) ↔ GeneratesLattice S := by
  constructor <;> intro h v <;> induction h v
  · exact .zero
  · exact .of (by assumption)
  · exact .add (by assumption) (by assumption)
  · exact .neg (by assumption)
  · exact .trivial
  · exact .of (by assumption)
  · exact .tensor (by assumption) (by assumption)
  · exact .dual (by assumption)

def hit (n : ℕ) (x : ℤ) := (-(n : ℤ) ≤ x ∧ x ≤ n) ∧ (x + n) % 2 = 0

lemma cg (m n B : ℕ) (w : ℤ) (hb : m ≤ B) :
    sl2CharMul (sl2IrrepChar m) (sl2IrrepChar n) B w = sl2CGSum m n w := by
  classical
  let A (j : ℕ) := hit m (j - (B : ℤ)) ∧ hit n (w - (j - (B : ℤ)))
  let C (k : ℕ) := hit (m + n - 2*k) w
  have prod (j : ℕ) : sl2IrrepChar m (j - (B : ℤ)) *
      sl2IrrepChar n (w - (j - (B : ℤ))) = if A j then 1 else 0 := by
    unfold A hit sl2IrrepChar
    split_ifs <;> simp_all
  have term (k : ℕ) : sl2IrrepChar (m+n-2*k) w = if C k then 1 else 0 := by
    unfold C hit sl2IrrepChar
    split_ifs <;> rfl
  unfold sl2CharMul sl2CGSum
  rw [isum, isum]
  simp only [prod, term]
  rw [Fin.sum_univ_eq_sum_range (fun j => if A j then (1 : ℤ) else 0),
    Fin.sum_univ_eq_sum_range (fun k => if C k then (1 : ℤ) else 0),
    ← Finset.sum_filter, ← Finset.sum_filter]
  let d := max 0 ((w + m - n) / 2)
  let f (j : ℕ) := (((j : ℤ) - B + m) / 2 - d).toNat
  let g (k : ℕ) := (2 * ((k : ℤ) + d) - m + B).toNat
  refine Finset.sum_bij' (fun j _ => f j) (fun k _ => g k) ?_ ?_ ?_ ?_ (by intros; rfl)
  all_goals
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    try rw [Finset.mem_filter, Finset.mem_range]
    simp only [A, C, hit, f, g, d] at hx ⊢
    omega

lemma oddGen (S : ℕ → Prop) :
    (∀ m, SL2TensorGen S m) ↔ ∃ n, S n ∧ n % 2 = 1 := by
  constructor
  · intro h
    by_contra hn
    have aux (m) (hm : SL2TensorGen S m) : m % 2 = 0 := by
      induction hm with
      | trivial => rfl
      | @of n hs => by_contra h'; exact hn ⟨n, hs, by omega⟩
      | cg_summand => omega
    exact absurd (aux 1 (h 1)) (by decide)
  · rintro ⟨n, hn, ho⟩
    have a : SL2TensorGen S n := .of hn
    have b : SL2TensorGen S 2 := by
      have t := SL2TensorGen.cg_summand (k := n-1) a a (by omega)
      rwa [show n+n-2*(n-1) = 2 by omega] at t
    have c : SL2TensorGen S 1 := by
      clear hn
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases e : n = 1
        · exact e ▸ a
        have t := SL2TensorGen.cg_summand (k := 2) a b (by omega)
        exact ih _ (by omega) (by omega) t
    intro m
    induction m with
    | zero => exact .trivial
    | succ m ih => exact .cg_summand (k := 0) ih c (Nat.zero_le _)

def spanG (S : ZVec r → Prop) : AddSubgroup (ZVec r) where
  carrier := {v | InZSpan S v}
  zero_mem' := .zero
  add_mem' := InZSpan.add
  neg_mem' := InZSpan.neg

def proj (S : ZVec r → Prop) := QuotientAddGroup.mk' (spanG S)

lemma killed (v : ZVec r) : proj S v = 0 ↔ InZSpan S v :=
  QuotientAddGroup.eq_zero_iff v

def E (r k : ℕ) : ZVec r := fun j => if j.val + 1 = k then 1 else 0

lemma basisE (i : Fin r) : E r (i.val+1) = zBasis i := by
  funext j
  simp [E, zBasis, Fin.ext_iff]

lemma out (k : ℕ) (h : k = 0 ∨ r < k) : E r k = 0 := by
  funext j
  exact if_neg (by omega)

variable {G : Type} [AddCommGroup G]

lemma expand (f : ZVec r →+ G) (v : ZVec r) :
    f v = ∑ i, v i • f (E r (i.val+1)) := by
  simp only [← map_zsmul, ← map_sum]
  congr 1
  funext j
  simp [Finset.sum_apply, basisE, zBasis]

lemma link {i j k : Fin s} (a : DynkinConnected R i j) (b : DynkinConnected R k j) :
    DynkinConnected R i k := by
  induction b with
  | refl => exact a
  | @step u v w h b ih =>
    have step : DynkinConnected R v u :=
      .step (mt (R.cartan_zero_symm v u).mp h) (.refl u)
    have c := ih a
    clear a ih h b
    induction c with
    | refl => exact step
    | step e _ recu => exact .step e (recu step)

lemma connected (R : RootDatum r r) (hr : 0 < r)
    (prev : ∀ i : Fin r, 0 < i.val → ∃ j : Fin r, j.val < i.val ∧
      zDot (R.simpleRoot i) (R.simpleCoroot j) ≠ 0) (i j : Fin r) :
    DynkinConnected R i j := by
  have aux (k : ℕ) (u : Fin r) (hu : u.val = k) : DynkinConnected R u ⟨0, hr⟩ := by
    induction k using Nat.strong_induction_on generalizing u with
    | h k ih =>
      by_cases h : 0 < u.val
      · obtain ⟨v, e, a⟩ := prev u h
        exact .step a (ih v.val (by omega) v rfl)
      · rw [show u = ⟨0, hr⟩ by ext; simp; omega]
        exact .refl _
  exact link (aux _ i rfl) (aux _ j rfl)

lemma chain (f : ZVec r →+ G) (l : ℕ)
    (rel : ∀ k, k + 2 ≤ l →
      f (E r (k+1) + E r (k+1) - E r k - E r (k+2)) = 0)
    (t : ℕ) (ht : t ≤ l) : f (E r t) = t • f (E r 1) := by
  induction t using Nat.twoStepInduction with
  | zero => rw [out 0 (Or.inl rfl), map_zero, zero_smul]
  | one => rw [one_smul]
  | more k a b =>
    have h := rel k ht
    rw [map_sub, map_sub, map_add, a (by omega), b (by omega), sub_eq_zero] at h
    rw [← h]
    simp only [succ_nsmul]
    abel

lemma spanMap {f : ZVec r →+ G} {P : G → Prop}
    (z : P 0) (a : ∀ {x y}, P x → P y → P (x+y)) (b : ∀ {x}, P x → P (-x))
    (base : ∀ v, S v → P (f v)) {v} (h : InZSpan S v) : P (f v) := by
  induction h with
  | zero => change P (f 0); rwa [map_zero]
  | of h => exact base _ h
  | @add x y _ _ u v => change P (f (x+y)); rw [map_add]; exact a u v
  | @neg x _ u => change P (f (-x)); rw [map_neg]; exact b u

variable {n : ℕ}

def wt (n : ℕ) : ZVec (n-1) →+ ℤ where
  toFun := slWeightSum n
  map_zero' := by simp [slWeightSum, isum]
  map_add' := by simp [slWeightSum, isum, mul_add, Finset.sum_add_distrib]

lemma wtE (k : ℕ) (h : k < n) : wt n (E (n-1) k) = k := by
  cases k with
  | zero => rw [out 0 (Or.inl rfl), map_zero]; rfl
  | succ k =>
    rw [basisE (⟨k, by omega⟩ : Fin (n-1))]
    simp [wt, slWeightSum, isum, zBasis]

lemma slRow (i : Fin (n-1)) :
    (slRootDatum n).simpleRoot i =
      E (n-1) (i.val+1) + E (n-1) (i.val+1) - E (n-1) i.val - E (n-1) (i.val+2) := by
  change slSimpleRoot n i = _
  funext j
  simp only [slSimpleRoot, Pi.sub_apply, Pi.add_apply, E]
  split_ifs <;> omega

lemma slDiv (v) (hv : InRootLattice (slRootDatum n) v) : (n : ℤ) ∣ wt n v := by
  refine spanMap (P := fun x : ℤ => (n : ℤ) ∣ x) (dvd_zero _)
    (fun a b => dvd_add a b) (fun a => dvd_neg.mpr a) ?_ hv
  rintro _ ⟨i, rfl⟩
  rw [slRow, map_sub, map_sub, map_add, wtE _ (by omega), wtE _ (by omega)]
  by_cases h : i.val + 2 < n
  · rw [wtE _ h]
    rw [show (↑(i.val+1) : ℤ) + ↑(i.val+1) - ↑i.val - ↑(i.val+2) = 0 by omega]
    exact dvd_zero _
  · rw [out _ (Or.inr (by omega)), map_zero]
    exact dvd_of_eq (by omega)

lemma reduceSL (_hn : 2 ≤ n) (f : ZVec (n-1) →+ G)
    (hr : ∀ i, f ((slRootDatum n).simpleRoot i) = 0) :
    (n : ℤ) • f (E (n-1) 1) = 0 ∧ ∀ v, f v = wt n v • f (E (n-1) 1) := by
  have a := chain f n (by
    intro k hk
    simpa only [slRow] using hr ⟨k, by omega⟩)
  constructor
  · rw [natCast_zsmul, ← a n le_rfl, out _ (Or.inr (by omega)), map_zero]
  · intro v
    rw [expand f v]
    change _ = slWeightSum n v • _
    rw [slWeightSum, isum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [a _ (by omega), ← natCast_zsmul, ← mul_smul, mul_comm]

lemma lattice (n : ℕ) (hn : 2 ≤ n) (v : ZVec (n-1)) :
    InRootLattice (slRootDatum n) v ↔ (n : ℤ) ∣ slWeightSum n v := by
  refine ⟨slDiv v, ?_⟩
  let T := fun w => ∃ i, w = (slRootDatum n).simpleRoot i
  obtain ⟨a, b⟩ := reduceSL hn (proj T) (fun i => killed _ |>.mpr (.of ⟨i, rfl⟩))
  change (n : ℤ) ∣ wt n v → InZSpan T v
  rintro ⟨k, hk⟩
  rw [← killed, b, hk, mul_comm, mul_smul, a, smul_zero]

lemma mult {T : ℤ → Prop} {x} (h : InZSpan1 T x) (k : ℤ) : InZSpan1 T (k*x) := by
  let H : AddSubgroup ℤ := {
    carrier := {t | InZSpan1 T t}
    zero_mem' := .zero
    add_mem' := InZSpan1.add
    neg_mem' := InZSpan1.neg }
  change k*x ∈ H
  simpa only [zsmul_eq_mul, Int.cast_id] using H.zsmul_mem (show x ∈ H from h) k

lemma divides {T : ℤ → Prop} {x d : ℤ} (base : ∀ a, T a → d ∣ a)
    (h : InZSpan1 T x) : d ∣ x := by
  induction h with
  | zero => exact dvd_zero _
  | of h => exact base _ h
  | add _ _ p q => exact dvd_add p q
  | neg _ p => exact dvd_neg.mpr p

def chars (n : ℕ) (S : ZVec (n-1) → Prop) (x : ℤ) :=
  (∃ μ, S μ ∧ x = wt n μ) ∨ x = (n : ℤ)

lemma family (n : ℕ) (hn : 2 ≤ n) (S : ZVec (n-1) → Prop) :
    (∀ v, TensorWeightClosure (slRootDatum n) S v) ↔ InZSpan1 (chars n S) 1 := by
  rw [general]
  constructor
  · rintro ⟨_, h⟩
    have a (v) : InZSpan1 (chars n S) (wt n v) := by
      refine spanMap (P := InZSpan1 (chars n S)) .zero InZSpan1.add InZSpan1.neg ?_ (h v)
      rintro u (hu | hu)
      · exact .of (.inl ⟨u, hu, rfl⟩)
      · obtain ⟨k, hk⟩ := slDiv u hu
        rw [hk, mul_comm]
        exact mult (.of (.inr rfl)) _
    simpa only [wtE 1 (by omega : 1 < n), Nat.cast_one] using a (E (n-1) 1)
  · intro h
    constructor
    · have act : ∃ μ, S μ ∧ ∃ j, μ j ≠ 0 := by
        by_contra e
        have h1 : (n : ℤ) ∣ 1 := by
          refine divides ?_ h
          rintro _ (⟨μ, hμ, rfl⟩ | rfl)
          · have t : μ = 0 := by
              funext j
              exact Classical.byContradiction fun hj => e ⟨μ, hμ, j, hj⟩
            rw [t, map_zero]
            exact dvd_zero _
          · exact dvd_refl _
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) h1
        omega
      obtain ⟨μ, hμ, j, hj⟩ := act
      intro i
      refine ⟨j, connected _ (by omega) ?_ i j, μ, hμ, ?_⟩
      · intro u hu
        refine ⟨⟨u.val-1, by omega⟩, by simp; omega, ?_⟩
        change zDot (slSimpleRoot n u) (zBasis _) ≠ 0
        rw [dot]
        simp only [slSimpleRoot]
        split_ifs <;> omega
      · change zDot μ (zBasis j) ≠ 0
        rwa [dot]
    · let T := fun v => S v ∨ InRootLattice (slRootDatum n) v
      obtain ⟨a, b⟩ := reduceSL hn (proj T)
        (fun i => (killed _).mpr (.of (.inr (.of ⟨i, rfl⟩))))
      have kill (x) (hx : InZSpan1 (chars n S) x) : x • proj T (E (n-1) 1) = 0 := by
        induction hx with
        | zero => exact zero_smul _ _
        | of hx =>
          rcases hx with ⟨μ, hμ, rfl⟩ | rfl
          · rw [← b]
            exact (killed _).mpr (.of (.inl hμ))
          · exact a
        | add _ _ p q => rw [add_zsmul, p, q, add_zero]
        | neg _ p => rw [neg_smul, p, neg_zero]
      have c := kill 1 h
      rw [one_smul] at c
      intro v
      change InZSpan T v
      rw [← killed, b, c, smul_zero]

lemma single (n : ℕ) (hn : 2 ≤ n) (w : ZVec (n-1)) :
    (∀ v, TensorWeightClosure (slRootDatum n) (fun u => u = w) v) ↔
      Nat.Coprime (slWeightSum n w).natAbs n := by
  rw [family n hn]
  change _ ↔ Int.gcd (wt n w) (n : ℤ) = 1
  constructor
  · intro h
    have d : (Int.gcd (wt n w) n : ℤ) ∣ 1 := by
      refine divides ?_ h
      rintro _ (⟨μ, rfl, rfl⟩ | rfl)
      · exact Int.gcd_dvd_left _ _
      · exact Int.gcd_dvd_right _ _
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast d)
  · intro h
    obtain ⟨a, b, e⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h
    rw [← e]
    exact .add (mult (.of (.inl ⟨w, rfl, rfl⟩)) a) (mult (.of (.inr rfl)) b)

lemma std (n : ℕ) (hn : 2 ≤ n) :
    ∀ v, TensorWeightClosure (slRootDatum n) (fun u => u = slStdWeight n hn) v := by
  rw [single n hn]
  simp [slStdWeight, slWeightSum, isum, zBasis]

lemma adj (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∀ v, TensorWeightClosure (slRootDatum n) (fun u => u = slAdjWeight n hn) v := by
  have a : slWeightSum n (slAdjWeight n hn) = n := by
    change wt n (zBasis ⟨0, by omega⟩ + zBasis ⟨n-2, by omega⟩) = n
    rw [map_add]
    simp [wt, slWeightSum, isum, zBasis]
    omega
  rw [single n hn, a]
  simp [Nat.Coprime]
  omega

variable {m : ℕ}

lemma stem (hm : 3 ≤ m) (i : Fin m) (hi : i.val < m-3) :
    (spinRootDatum m).simpleRoot i =
      E m (i.val+1) + E m (i.val+1) - E m i.val - E m (i.val+2) := by
  change spinSimpleRoot m i = _
  funext j
  simp only [spinSimpleRoot, Pi.sub_apply, Pi.add_apply, E]
  split_ifs <;> (try unfold spinAdj at *) <;> omega

lemma fork (hm : 3 ≤ m) (i : Fin m) (hi : i.val = m-3) :
    (spinRootDatum m).simpleRoot i =
      E m (m-2) + E m (m-2) - E m (m-3) - E m (m-1) - E m m := by
  change spinSimpleRoot m i = _
  funext j
  simp only [spinSimpleRoot, Pi.sub_apply, Pi.add_apply, E]
  split_ifs <;> (try unfold spinAdj at *) <;> omega

lemma tip (hm : 3 ≤ m) (i : Fin m) (hi : m-3 < i.val) :
    (spinRootDatum m).simpleRoot i =
      E m (i.val+1) + E m (i.val+1) - E m (m-2) := by
  change spinSimpleRoot m i = _
  funext j
  simp only [spinSimpleRoot, Pi.sub_apply, Pi.add_apply, E]
  split_ifs <;> (try unfold spinAdj at *) <;> omega

lemma spinConn (hm : 3 ≤ m) (i j : Fin m) : DynkinConnected (spinRootDatum m) i j := by
  refine connected _ (by omega) ?_ i j
  intro u hu
  let v : Fin m := ⟨min (u.val-1) (m-3), by omega⟩
  have hv : v.val < u.val := by dsimp [v]; omega
  have ha : spinAdj m u.val v.val := by unfold spinAdj; dsimp [v]; omega
  refine ⟨v, hv, ?_⟩
  change zDot (spinSimpleRoot m u) (zBasis v) ≠ 0
  rw [dot, spinSimpleRoot, if_neg (ne_of_lt hv), if_pos ha]
  decide

lemma spinGen (hm : 3 ≤ m) (S : ZVec m → Prop)
    (hp : S (E m (m-1))) (hq : m % 2 = 1 ∨ S (E m m)) :
    ∀ v, TensorWeightClosure (spinRootDatum m) S v := by
  apply (general _ _).mpr
  constructor
  · intro i
    let j : Fin m := ⟨m-2, by omega⟩
    refine ⟨j, spinConn hm i j, _, hp, ?_⟩
    change zDot (E m (m-1)) (zBasis j) ≠ 0
    rw [dot, E, if_pos (by dsimp [j]; omega)]
    decide
  · let T := fun v => S v ∨ InRootLattice (spinRootDatum m) v
    let f := proj T
    have root (i) : f ((spinRootDatum m).simpleRoot i) = 0 :=
      (killed _).mpr (.of (.inr (.of ⟨i, rfl⟩)))
    have p : f (E m (m-1)) = 0 := (killed _).mpr (.of (.inl hp))
    have c := chain f (m-2) (by
      intro k hk
      have h := root ⟨k, by omega⟩
      rw [stem hm _ (by simp; omega)] at h
      exact h)
    have a := root ⟨m-2, by omega⟩
    have b := root ⟨m-1, by omega⟩
    have d := root ⟨m-3, by omega⟩
    rw [tip hm _ (by simp; omega)] at a b
    dsimp only at a b
    rw [show m-2+1 = m-1 by omega, map_sub, map_add, p, add_zero, sub_eq_zero] at a
    rw [show m-1+1 = m by omega, map_sub, map_add, ← a, sub_zero] at b
    rw [fork hm _ rfl, map_sub, map_sub, map_sub, map_add, ← a, p, add_zero,
      sub_zero, sub_eq_zero] at d
    have eq : f (E m m) = f (E m 1) := by
      have u := c (m-2) le_rfl
      rw [← a, show m-2 = m-3+1 by omega, succ_nsmul, ← c _ (by omega)] at u
      rw [← d, u]
      abel
    have z : f (E m 1) = 0 := by
      rcases hq with odd | hq
      · rw [eq, ← two_nsmul] at b
        have u := c (m-2) le_rfl
        rw [← a, show m-2 = (m/2-1)*2+1 by omega, succ_nsmul, mul_smul,
          b, smul_zero, zero_add] at u
        exact u.symm
      · rw [← eq]
        exact (killed _).mpr (.of (.inl hq))
    intro v
    change InZSpan T v
    apply (killed _).mp
    change f v = 0
    rw [expand]
    apply Finset.sum_eq_zero
    intro i _
    rcases le_or_gt (i.val+1) (m-2) with hi | hi
    · rw [c _ hi, z, smul_zero, smul_zero]
    · rcases show i.val+1 = m-1 ∨ i.val+1 = m by omega with e | e
      · rw [e, p, smul_zero]
      · rw [e, eq, z, smul_zero]

def test (m : ℕ) (p : ℤ) (k : ℕ) : ℤ :=
  if k ≤ m-2 then k else if k = m-1 then p else 1-p

def parity (m : ℕ) (p : ℤ) : ZVec m →+ ℤ where
  toFun v := ∑ i, test m p (i.val+1) * v i
  map_zero' := by simp
  map_add' := by simp [mul_add, Finset.sum_add_distrib]

lemma parE (p : ℤ) (k : ℕ) (h : k ≤ m) : parity m p (E m k) = test m p k := by
  cases k with
  | zero => rw [out 0 (Or.inl rfl), map_zero]; simp [test]
  | succ k =>
    rw [basisE (⟨k, by omega⟩ : Fin m)]
    simp [parity, zBasis]

lemma rootEven (hm : 3 ≤ m) (he : m % 2 = 0) (p : ℤ)
    (v) (hv : InRootLattice (spinRootDatum m) v) : 2 ∣ parity m p v := by
  refine spanMap (P := fun x : ℤ => 2 ∣ x) (dvd_zero _)
    (fun a b => dvd_add a b) (fun a => dvd_neg.mpr a) ?_ hv
  rintro _ ⟨i, rfl⟩
  rcases lt_trichotomy i.val (m-3) with e | e | e
  · rw [stem hm i e, map_sub, map_sub, map_add, parE _ _ (by omega),
      parE _ _ (by omega), parE _ _ (by omega)]
    unfold test
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    omega
  · rw [fork hm i e, map_sub, map_sub, map_sub, map_add, parE _ _ (by omega),
      parE _ _ (by omega), parE _ _ (by omega), parE _ _ (by omega)]
    unfold test
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_pos rfl,
      if_neg (by omega), if_neg (by omega)]
    omega
  · rw [tip hm i e, map_sub, map_add, parE _ _ (by omega), parE _ _ (by omega)]
    have a : test m p (m-2) = ↑(m-2 : ℕ) := if_pos le_rfl
    rw [a]
    omega

lemma noSingle (hm : 3 ≤ m) (he : m % 2 = 0) (w : ZVec m)
    (h : ∀ v, TensorWeightClosure (spinRootDatum m) (fun u => u = w) v) : False := by
  have gen := ((general _ _).mp h).2
  have aux (f : ZVec m →+ ℤ) (hr : ∀ v, InRootLattice (spinRootDatum m) v → 2 ∣ f v)
      (hw : 2 ∣ f w) (v) : 2 ∣ f v := by
    refine spanMap (P := fun x : ℤ => 2 ∣ x) (dvd_zero _)
      (fun a b => dvd_add a b) (fun a => dvd_neg.mpr a) ?_ (gen v)
    rintro u (rfl | hu)
    · exact hw
    · exact hr u hu
  have a : ¬ 2 ∣ parity m 0 w := by
    intro e
    have d := aux _ (rootEven hm he 0) e (E m m)
    rw [parE _ _ le_rfl, test, if_neg (by omega), if_neg (by omega)] at d
    omega
  have b : ¬ 2 ∣ parity m 1 w := by
    intro e
    have d := aux _ (rootEven hm he 1) e (E m (m-1))
    rw [parE _ _ (by omega), test, if_neg (by omega), if_pos rfl] at d
    omega
  have d := aux (parity m 0 + parity m 1)
    (fun v hv => dvd_add (rootEven hm he 0 v hv) (rootEven hm he 1 v hv))
    (by rw [AddMonoidHom.add_apply]; omega) (E m m)
  rw [AddMonoidHom.add_apply, parE _ _ le_rfl, parE _ _ le_rfl] at d
  unfold test at d
  simp only [if_neg (by omega : ¬ m ≤ m-2), if_neg (by omega : m ≠ m-1)] at d
  omega

lemma plus (hm : 3 ≤ m) : E m (m-1) = spinHalfPlus m hm := by
  unfold spinHalfPlus
  rw [← basisE]
  apply congrArg (E m)
  simp only [Fin.val_mk]
  omega

lemma minus (hm : 3 ≤ m) : E m m = spinHalfMinus m hm := by
  unfold spinHalfMinus
  rw [← basisE]
  apply congrArg (E m)
  simp only [Fin.val_mk]
  omega

end Gen

theorem OMA.solution : type_of% @OMA.S_mo_130570.main := by
  refine ⟨fun _ _ => Gen.general, Gen.torus, ⟨Gen.cg, Gen.oddGen⟩, ?_, ?_⟩
  · intro n hn
    exact ⟨Gen.lattice n hn, Gen.family n hn, Gen.single n hn, Gen.std n hn, Gen.adj n hn⟩
  · intro m hm
    exact ⟨fun h => Gen.spinGen hm _ (Gen.plus hm) (.inl h),
      fun h => ⟨Gen.noSingle hm h, Gen.spinGen hm _ (.inl (Gen.plus hm)) (.inr (.inr (Gen.minus hm)))⟩⟩
