import OMAStatements.S_mo_393354
import Mathlib

-- Credit: @pankajarm
-- Barcode decomposition (Gabriel / Crawley-Boevey type A_m) proved via a longest-bar splitting argument;
-- uniqueness via rank invariants. Own proof, no external source consulted.

namespace OMA.X305W3
open OMA.S_mo_393354

section FieldDef
variable {K : Type}

lemma sf_add_zero (F : SimpleField K) (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

lemma sf_mul_one (F : SimpleField K) (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

lemma sf_add_mul (F : SimpleField K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

lemma sf_mul_zero (F : SimpleField K) (c : K) : F.mul c F.zero = F.zero := by
  have h1 : F.add (F.mul c F.zero) (F.mul c F.zero) = F.mul c F.zero := by
    rw [← F.mul_add, F.zero_add]
  have h2 := congrArg (F.add (F.neg (F.mul c F.zero))) h1
  rw [← F.add_assoc, F.neg_add_cancel, F.zero_add] at h2
  exact h2

lemma sf_zero_mul (F : SimpleField K) (c : K) : F.mul F.zero c = F.zero := by
  rw [F.mul_comm, sf_mul_zero]

def sfInv (F : SimpleField K) (a : K) : K :=
  @ite _ (a = F.zero) (F.decEq a F.zero) F.zero (F.inv a)

def sfNat (F : SimpleField K) : ℕ → K
  | 0 => F.zero
  | n + 1 => F.add (sfNat F n) F.one

def sfInt (F : SimpleField K) : ℤ → K
  | Int.ofNat n => sfNat F n
  | Int.negSucc n => F.neg (sfNat F (n + 1))

def sfField (F : SimpleField K) : Field K :=
  letI i0 : Zero K := ⟨F.zero⟩
  letI ia : Add K := ⟨F.add⟩
  letI ineg : Neg K := ⟨F.neg⟩
  { add := F.add
    zero := F.zero
    neg := F.neg
    mul := F.mul
    one := F.one
    inv := sfInv F
    add_assoc := F.add_assoc
    zero_add := F.zero_add
    add_zero := sf_add_zero F
    add_comm := F.add_comm
    neg_add_cancel := F.neg_add_cancel
    mul_assoc := F.mul_assoc
    one_mul := F.one_mul
    mul_one := sf_mul_one F
    left_distrib := F.mul_add
    right_distrib := sf_add_mul F
    zero_mul := sf_zero_mul F
    mul_zero := sf_mul_zero F
    mul_comm := F.mul_comm
    exists_pair_ne := ⟨F.zero, F.one, F.zero_ne_one⟩
    mul_inv_cancel := fun a ha => by
      show F.mul a (sfInv F a) = F.one
      unfold sfInv
      rw [@if_neg _ (F.decEq a F.zero) ha, F.mul_comm]
      exact F.inv_mul_cancel a ha
    inv_zero := by
      show sfInv F F.zero = F.zero
      unfold sfInv
      exact @if_pos _ (F.decEq F.zero F.zero) rfl _ _ _
    nsmul := nsmulRec
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := zsmulRec
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    natCast := sfNat F
    natCast_zero := rfl
    natCast_succ := fun _ => rfl
    intCast := sfInt F
    intCast_ofNat := fun _ => rfl
    intCast_negSucc := fun _ => rfl
    ratCast := fun q => F.mul (sfInt F q.num) (sfInv F (sfNat F q.den))
    ratCast_def := fun _ => rfl
    nnratCast := fun q => F.mul (sfNat F q.num) (sfInv F (sfNat F q.den))
    nnratCast_def := fun _ => rfl
    qsmul := fun q x => F.mul (F.mul (sfInt F q.num) (sfInv F (sfNat F q.den))) x
    qsmul_def := fun _ _ => rfl
    nnqsmul := fun q x => F.mul (F.mul (sfNat F q.num) (sfInv F (sfNat F q.den))) x
    nnqsmul_def := fun _ _ => rfl }

end FieldDef


structure PM (K : Type) [Field K] (m : ℕ) where
  d : Fin m → ℕ
  f : ∀ (i : ℕ) (hi : i + 1 < m),
    (Fin (d ⟨i, Nat.lt_of_succ_lt hi⟩) → K) →ₗ[K] (Fin (d ⟨i + 1, hi⟩) → K)

section Abstract
variable {K : Type} [Field K] {m : ℕ}

abbrev PM.V (P : PM K m) (i : Fin m) : Type := Fin (P.d i) → K

def castL (P : PM K m) (j : Fin m) (i : ℕ) (hi : i < m) (e : j.val = i) :
    P.V j →ₗ[K] P.V ⟨i, hi⟩ :=
  LinearMap.funLeft K K (Fin.cast (congrArg P.d (Fin.ext e.symm : (⟨i, hi⟩ : Fin m) = j)))

def psi (P : PM K m) (j : Fin m) : ∀ (i : ℕ) (hi : i < m), P.V j →ₗ[K] P.V ⟨i, hi⟩
  | 0, hi => if e : j.val = 0 then castL P j 0 hi e else 0
  | i + 1, hi => if e : j.val = i + 1 then castL P j (i + 1) hi e
      else (P.f i hi).comp (psi P j i (Nat.lt_of_succ_lt hi))

lemma psi_eq (P : PM K m) (j : Fin m) (i : ℕ) (hi : i < m) (e : j.val = i) :
    psi P j i hi = castL P j i hi e := by
  cases i with
  | zero => rw [psi, dif_pos e]
  | succ i => rw [psi, dif_pos e]

lemma psi_self (P : PM K m) (i : ℕ) (hi : i < m) (x : P.V ⟨i, hi⟩) :
    psi P ⟨i, hi⟩ i hi x = x := by
  rw [psi_eq P _ i hi rfl]; rfl

lemma psi_succ (P : PM K m) (j : Fin m) (i : ℕ) (hi : i + 1 < m) (h : j.val ≤ i) (x : P.V j) :
    psi P j (i + 1) hi x = P.f i hi (psi P j i (Nat.lt_of_succ_lt hi) x) := by
  rw [psi, dif_neg (by omega)]; rfl

lemma psi_lt (P : PM K m) (j : Fin m) : ∀ (i : ℕ) (hi : i < m), i < j.val → psi P j i hi = 0
  | 0, hi, h => by rw [psi, dif_neg (by omega)]
  | i + 1, hi, h => by
    rw [psi, dif_neg (by omega), psi_lt P j i _ (by omega), LinearMap.comp_zero]

lemma psi_comp (P : PM K m) (b : ℕ) (hb : b < m) (i : ℕ) (hi : i < m) (hbi : b ≤ i)
    (x : P.V ⟨b, hb⟩) : ∀ (j : ℕ) (hj : j < m), i ≤ j →
    psi P ⟨i, hi⟩ j hj (psi P ⟨b, hb⟩ i hi x) = psi P ⟨b, hb⟩ j hj x := by
  intro j
  induction j with
  | zero =>
    intro hj hij
    have : i = 0 := by omega
    subst this
    rw [psi_self]
  | succ j ih =>
    intro hj hij
    rcases Nat.lt_or_ge j i with h | h
    · have : i = j + 1 := by omega
      subst this
      rw [psi_self]
    · rw [psi_succ P _ j hj h, psi_succ P _ j hj (by show b ≤ j; omega), ih _ h]

lemma psi_f (P : PM K m) (i : ℕ) (hi : i + 1 < m) (j : ℕ) (hj : j < m) (hij : i + 1 ≤ j)
    (x : P.V ⟨i, Nat.lt_of_succ_lt hi⟩) :
    psi P ⟨i + 1, hi⟩ j hj (P.f i hi x) = psi P ⟨i, Nat.lt_of_succ_lt hi⟩ j hj x := by
  have h1 : psi P ⟨i, Nat.lt_of_succ_lt hi⟩ (i + 1) hi x = P.f i hi x := by
    rw [psi_succ P _ i hi le_rfl, psi_self]
  rw [← h1, psi_comp P i _ (i + 1) hi (by omega) x j hj hij]

def Inv (P : PM K m) (N : ∀ i, Submodule K (P.V i)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < m) (x : P.V ⟨i, Nat.lt_of_succ_lt hi⟩),
    x ∈ N ⟨i, Nat.lt_of_succ_lt hi⟩ → P.f i hi x ∈ N ⟨i + 1, hi⟩

lemma psi_mem (P : PM K m) (N : ∀ i, Submodule K (P.V i)) (hN : Inv P N)
    (b : ℕ) (hb : b < m) (x : P.V ⟨b, hb⟩) (hx : x ∈ N ⟨b, hb⟩) :
    ∀ (i : ℕ) (hi : i < m), psi P ⟨b, hb⟩ i hi x ∈ N ⟨i, hi⟩ := by
  intro i
  induction i with
  | zero =>
    intro hi
    by_cases h : b = 0
    · subst h; rw [psi_self]; exact hx
    · rw [psi_lt P _ 0 hi (by show 0 < b; omega)]; exact zero_mem _
  | succ i ih =>
    intro hi
    rcases Nat.lt_or_ge i b with h | h
    · by_cases h' : b = i + 1
      · subst h'; rw [psi_self]; exact hx
      · rw [psi_lt P _ _ hi (by show i + 1 < b; omega)]; exact zero_mem _
    · rw [psi_succ P _ i hi h]; exact hN i hi _ (ih _)

structure BarSys (P : PM K m) (N : ∀ i, Submodule K (P.V i)) (B : List (Interval m)) where
  w : Fin B.length → ∀ i : Fin m, P.V i
  mem : ∀ k i, w k i ∈ N i
  zero : ∀ k (i : Fin m), ¬ ((B.get k).birth ≤ i.val ∧ i.val ≤ (B.get k).death) → w k i = 0
  step : ∀ k (i : ℕ) (hi : i + 1 < m), (B.get k).birth ≤ i →
    P.f i hi (w k ⟨i, Nat.lt_of_succ_lt hi⟩) = w k ⟨i + 1, hi⟩
  indep : ∀ (i : Fin m) (c : Fin B.length → K), ∑ k, c k • w k i = 0 →
    ∀ k, (B.get k).birth ≤ i.val ∧ i.val ≤ (B.get k).death → c k = 0
  span : ∀ (i : Fin m) (x : P.V i), x ∈ N i → ∃ c : Fin B.length → K, x = ∑ k, c k • w k i

def emptySys (P : PM K m) (N : ∀ i, Submodule K (P.V i)) (h : ∀ i, N i = ⊥) :
    BarSys P N [] where
  w := fun k => Fin.elim0 k
  mem := fun k => Fin.elim0 k
  zero := fun k => Fin.elim0 k
  step := fun k => Fin.elim0 k
  indep := fun _ _ _ k => Fin.elim0 k
  span := fun i x hx => ⟨fun k => Fin.elim0 k, by
    rw [h i, Submodule.mem_bot] at hx; simp [hx]⟩

def Nsub (P : PM K m) (N : ∀ i, Submodule K (P.V i)) (b d : ℕ) (hd : d < m)
    (g : P.V ⟨d, hd⟩ →ₗ[K] K) (i : Fin m) : Submodule K (P.V i) :=
  if b ≤ i.val ∧ i.val ≤ d then N i ⊓ LinearMap.ker (g.comp (psi P i d hd)) else N i

lemma mem_Nsub (P : PM K m) (N : ∀ i, Submodule K (P.V i)) (b d : ℕ) (hd : d < m)
    (g : P.V ⟨d, hd⟩ →ₗ[K] K) (i : Fin m) (x : P.V i) :
    x ∈ Nsub P N b d hd g i ↔ x ∈ N i ∧ (b ≤ i.val ∧ i.val ≤ d → g (psi P i d hd x) = 0) := by
  unfold Nsub
  split_ifs with h
  · simp [Submodule.mem_inf, LinearMap.mem_ker, h]
  · simp [h]

lemma Nsub_inv (P : PM K m) (N : ∀ i, Submodule K (P.V i)) (hN : Inv P N) (b d : ℕ) (hd : d < m)
    (g : P.V ⟨d, hd⟩ →ₗ[K] K) (hmin : ∀ (i : ℕ) (hi : i < m), i < b → N ⟨i, hi⟩ = ⊥) :
    Inv P (Nsub P N b d hd g) := by
  intro i hi x hx
  rw [mem_Nsub] at hx ⊢
  refine ⟨hN i hi x hx.1, fun h => ?_⟩
  have h1 : b ≤ i + 1 := h.1
  have h2 : i + 1 ≤ d := h.2
  by_cases hbi : b ≤ i
  · have := hx.2 ⟨hbi, by show i ≤ d; omega⟩
    rw [psi_f P i hi d hd h2]; exact this
  · have h0 := hx.1
    rw [hmin i _ (by omega), Submodule.mem_bot] at h0
    rw [h0, map_zero, map_zero, map_zero]


end Abstract

section Ext
variable {K : Type} [Field K] {m : ℕ}

def newW (P : PM K m) (b : ℕ) (hb : b < m) (d : ℕ) (v : P.V ⟨b, hb⟩) (i : Fin m) : P.V i :=
  if b ≤ i.val ∧ i.val ≤ d then psi P ⟨b, hb⟩ i.val i.isLt v else 0

def extW (P : PM K m) (b : ℕ) (hb : b < m) (d : ℕ) (v : P.V ⟨b, hb⟩) (n : ℕ)
    (w : Fin n → ∀ i : Fin m, P.V i) : Fin (n + 1) → ∀ i : Fin m, P.V i :=
  Fin.cases (motive := fun _ => ∀ i : Fin m, P.V i) (newW P b hb d v) w

lemma sum_extW (P : PM K m) (b : ℕ) (hb : b < m) (d : ℕ) (v : P.V ⟨b, hb⟩) (n : ℕ)
    (w : Fin n → ∀ i : Fin m, P.V i) (c : Fin (n + 1) → K) (i : Fin m) :
    ∑ k, c k • extW P b hb d v n w k i = c 0 • newW P b hb d v i + ∑ k, c k.succ • w k i := by
  rw [Fin.sum_univ_succ]; rfl

noncomputable def extSys (P : PM K m) (N : ∀ i, Submodule K (P.V i)) (hN : Inv P N)
    (b : ℕ) (hb : b < m) (d : ℕ) (hd : d < m) (hbd : b ≤ d)
    (hmax : ∀ (hd1 : d + 1 < m), ∀ x ∈ N ⟨b, hb⟩, psi P ⟨b, hb⟩ (d + 1) hd1 x = 0)
    (v : P.V ⟨b, hb⟩) (hv : v ∈ N ⟨b, hb⟩) (g : P.V ⟨d, hd⟩ →ₗ[K] K)
    (hg : g (psi P ⟨b, hb⟩ d hd v) = 1) (B' : List (Interval m))
    (S : BarSys P (Nsub P N b d hd g) B') :
    BarSys P N (⟨b, d, hbd, hd⟩ :: B') where
  w := extW P b hb d v B'.length S.w
  mem := by
    intro k i
    refine Fin.cases ?_ (fun k => ?_) k
    · show newW P b hb d v i ∈ N i
      unfold newW
      split_ifs
      · exact psi_mem P N hN b hb v hv i.val i.isLt
      · exact zero_mem _
    · exact ((mem_Nsub P N b d hd g i _).1 (S.mem k i)).1
  zero := by
    intro k i hk
    revert hk
    refine Fin.cases ?_ (fun k => ?_) k
    · intro hk
      show newW P b hb d v i = 0
      unfold newW
      exact if_neg hk
    · intro hk
      exact S.zero k i hk
  step := by
    intro k i hi hk
    revert hk
    refine Fin.cases ?_ (fun k => ?_) k
    · intro hk
      have hk' : b ≤ i := hk
      show P.f i hi (newW P b hb d v _) = newW P b hb d v _
      unfold newW
      simp only
      rcases Nat.lt_or_ge i d with h | h
      · rw [if_pos ⟨hk', h.le⟩, if_pos ⟨by omega, h⟩, psi_succ P _ i hi hk']
      · rcases Nat.lt_or_ge d i with h' | h'
        · rw [if_neg (by omega), if_neg (by omega), map_zero]
        · have : i = d := by omega
          subst this
          rw [if_pos ⟨hk', le_rfl⟩, if_neg (by omega), ← psi_succ P _ i hi hk']
          exact hmax hi v hv
    · intro hk
      exact S.step k i hi hk
  indep := by
    intro i c hc0'
    have hc : c 0 • newW P b hb d v i + ∑ k, c k.succ • S.w k i = 0 := by
      rw [← sum_extW]; exact hc0'
    have hS : ∀ k, g (psi P i d hd (S.w k i)) = 0 ∨ ¬ (b ≤ i.val ∧ i.val ≤ d) := by
      intro k
      by_cases ha : b ≤ i.val ∧ i.val ≤ d
      · left; exact ((mem_Nsub P N b d hd g i _).1 (S.mem k i)).2 ha
      · right; exact ha
    have hc0 : b ≤ i.val ∧ i.val ≤ d → c 0 = 0 := by
      intro ha
      have h1 := congrArg (fun y => g (psi P i d hd y)) hc
      simp only [map_add, map_smul, map_sum, map_zero, smul_eq_mul] at h1
      have h2 : g (psi P i d hd (newW P b hb d v i)) = 1 := by
        unfold newW
        rw [if_pos ha]
        have := psi_comp P b hb i.val i.isLt ha.1 v d hd ha.2
        rw [← hg, ← this]
      rw [h2, mul_one] at h1
      have h3 : ∀ k, c k.succ * g (psi P i d hd (S.w k i)) = 0 := by
        intro k
        rcases hS k with h | h
        · rw [h, mul_zero]
        · exact absurd ha h
      simp only [h3, Finset.sum_const_zero, add_zero] at h1
      exact h1
    have hrest : ∑ k, c k.succ • S.w k i = 0 := by
      by_cases ha : b ≤ i.val ∧ i.val ≤ d
      · rw [hc0 ha, zero_smul, zero_add] at hc; exact hc
      · have : newW P b hb d v i = 0 := by unfold newW; rw [if_neg ha]
        rw [this, smul_zero, zero_add] at hc; exact hc
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · intro hk; exact hc0 hk
    · intro hk; exact S.indep i (fun k => c k.succ) hrest k hk
  span := by
    intro i x hx
    by_cases ha : b ≤ i.val ∧ i.val ≤ d
    · set c0 := g (psi P i d hd x) with hc0
      have hnew : g (psi P i d hd (newW P b hb d v i)) = 1 := by
        unfold newW
        rw [if_pos ha]
        have := psi_comp P b hb i.val i.isLt ha.1 v d hd ha.2
        rw [← hg, ← this]
      have hnewN : newW P b hb d v i ∈ N i := by
        unfold newW
        rw [if_pos ha]
        exact psi_mem P N hN b hb v hv i.val i.isLt
      have hy : x - c0 • newW P b hb d v i ∈ Nsub P N b d hd g i := by
        rw [mem_Nsub]
        refine ⟨Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hnewN), fun _ => ?_⟩
        rw [map_sub, map_smul, map_sub, map_smul, hnew, smul_eq_mul, mul_one, sub_self]
      obtain ⟨c', hc'⟩ := S.span i _ hy
      refine ⟨Fin.cons c0 c', ?_⟩
      refine Eq.trans ?_ (sum_extW P b hb d v _ S.w _ i).symm
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hc']
      abel
    · have hy : x ∈ Nsub P N b d hd g i := by
        rw [mem_Nsub]; exact ⟨hx, fun h => absurd h ha⟩
      obtain ⟨c', hc'⟩ := S.span i _ hy
      refine ⟨Fin.cons 0 c', ?_⟩
      refine Eq.trans ?_ (sum_extW P b hb d v _ S.w _ i).symm
      simp only [Fin.cons_zero, Fin.cons_succ, zero_smul, zero_add]
      exact hc'

end Ext

section Exist
variable {K : Type} [Field K] {m : ℕ}

theorem exists_sys (P : PM K m) : ∀ (n : ℕ) (N : ∀ i, Submodule K (P.V i)), Inv P N →
    ∑ i, Module.finrank K (N i) = n → ∃ B, Nonempty (BarSys P N B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N hN hn
  by_cases hall : ∀ i, N i = ⊥
  · exact ⟨[], ⟨emptySys P N hall⟩⟩
  push Not at hall
  classical
  have hex : ∃ b, ∃ hb : b < m, N ⟨b, hb⟩ ≠ ⊥ := by
    obtain ⟨i, hi⟩ := hall
    exact ⟨i.val, i.isLt, hi⟩
  obtain ⟨b, ⟨hb, hNb⟩, hbmin⟩ : ∃ b, (∃ hb : b < m, N ⟨b, hb⟩ ≠ ⊥) ∧
      ∀ i < b, ¬ ∃ hi : i < m, N ⟨i, hi⟩ ≠ ⊥ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i h => Nat.find_min hex h⟩
  have hmin : ∀ (i : ℕ) (hi : i < m), i < b → N ⟨i, hi⟩ = ⊥ := by
    intro i hi h
    by_contra hc
    exact hbmin i h ⟨hi, hc⟩
  let Q : ℕ → Prop := fun j => b ≤ j ∧ ∃ hj : j < m, ∃ x ∈ N ⟨b, hb⟩, psi P ⟨b, hb⟩ j hj x ≠ 0
  have hQb : Q b := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNb
    exact ⟨le_rfl, hb, x, hx, by rw [psi_self]; exact hx0⟩
  obtain ⟨d, hQd, hdmax⟩ : ∃ d, Q d ∧ ∀ j, d < j → j ≤ m → ¬ Q j :=
    ⟨Nat.findGreatest Q m, Nat.findGreatest_spec (le_of_lt hb) hQb,
      fun j h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
  obtain ⟨hbd, hd, v, hv, hv0⟩ := hQd
  have hmax : ∀ (hd1 : d + 1 < m), ∀ x ∈ N ⟨b, hb⟩, psi P ⟨b, hb⟩ (d + 1) hd1 x = 0 := by
    intro hd1 x hx
    by_contra hc
    exact hdmax (d + 1) (Nat.lt_succ_self d) (le_of_lt hd1) ⟨by omega, hd1, x, hx, hc⟩
  obtain ⟨q, hq⟩ : ∃ q, psi P ⟨b, hb⟩ d hd v q ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv0 (funext hc)
  let g : P.V ⟨d, hd⟩ →ₗ[K] K := (psi P ⟨b, hb⟩ d hd v q)⁻¹ • LinearMap.proj q
  have hg : g (psi P ⟨b, hb⟩ d hd v) = 1 := by
    simp only [g, LinearMap.smul_apply, LinearMap.coe_proj, Function.eval, smul_eq_mul]
    exact inv_mul_cancel₀ hq
  have hle : ∀ i, Nsub P N b d hd g i ≤ N i := by
    intro i x hx
    exact ((mem_Nsub P N b d hd g i x).1 hx).1
  have hlt : ∑ i, Module.finrank K (Nsub P N b d hd g i) < n := by
    rw [← hn]
    apply Finset.sum_lt_sum
    · intro i _
      exact Submodule.finrank_mono (hle i)
    · refine ⟨⟨b, hb⟩, Finset.mem_univ _, Submodule.finrank_lt_finrank_of_lt ?_⟩
      refine lt_of_le_of_ne (hle _) ?_
      intro heq
      have hv' : v ∈ Nsub P N b d hd g ⟨b, hb⟩ := by rw [heq]; exact hv
      have := ((mem_Nsub P N b d hd g _ v).1 hv').2 ⟨le_rfl, hbd⟩
      rw [hg] at this
      exact one_ne_zero this
  obtain ⟨B', ⟨S⟩⟩ := ih _ hlt (Nsub P N b d hd g) (Nsub_inv P N hN b d hd g hmin) rfl
  exact ⟨_, ⟨extSys P N hN b hb d hd hbd hmax v hv g hg B' S⟩⟩

theorem exists_top (P : PM K m) : ∃ B, Nonempty (BarSys P (fun _ => ⊤) B) :=
  exists_sys P _ (fun _ => ⊤) (fun _ _ _ _ => Submodule.mem_top) rfl

end Exist

section Iso
variable {K : Type} [Field K] {m : ℕ}

lemma li_sub (P : PM K m) (N : ∀ i, Submodule K (P.V i)) (B : List (Interval m))
    (S : BarSys P N B) (i : Fin m) :
    LinearIndependent K (fun s : {k : Fin B.length //
      (B.get k).birth ≤ i.val ∧ i.val ≤ (B.get k).death} => S.w s.1 i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg s
  let c : Fin B.length → K := fun k =>
    if h : (B.get k).birth ≤ i.val ∧ i.val ≤ (B.get k).death then g ⟨k, h⟩ else 0
  have hsum : ∑ k, c k • S.w k i = 0 := by
    rw [← hg, ← Fintype.sum_subtype_add_sum_subtype
      (fun k => (B.get k).birth ≤ i.val ∧ i.val ≤ (B.get k).death)]
    have h2 : ∑ k : {k : Fin B.length // ¬ ((B.get k).birth ≤ i.val ∧ i.val ≤ (B.get k).death)},
        c k • S.w k i = 0 :=
      Finset.sum_eq_zero (fun k _ => by rw [S.zero k.1 i k.2, smul_zero])
    rw [h2, add_zero]
    apply Finset.sum_congr rfl
    intro s _
    simp only [c, dif_pos s.2]
  have := S.indep i c hsum s.1 s.2
  simp only [c, dif_pos s.2] at this
  exact this

lemma sp_sub (P : PM K m) (B : List (Interval m)) (S : BarSys P (fun _ => ⊤) B) (i : Fin m) :
    ⊤ ≤ Submodule.span K (Set.range (fun s : {k : Fin B.length //
      (B.get k).birth ≤ i.val ∧ i.val ≤ (B.get k).death} => S.w s.1 i)) := by
  intro x _
  obtain ⟨c, rfl⟩ := S.span i x Submodule.mem_top
  apply Submodule.sum_mem
  intro k _
  by_cases h : (B.get k).birth ≤ i.val ∧ i.val ≤ (B.get k).death
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, h⟩, rfl⟩)
  · rw [S.zero k i h, smul_zero]; exact zero_mem _

noncomputable def sysBasis (P : PM K m) (B : List (Interval m)) (S : BarSys P (fun _ => ⊤) B)
    (i : Fin m) : Module.Basis {k : Fin B.length //
      (B.get k).birth ≤ i.val ∧ i.val ≤ (B.get k).death} K (P.V i) :=
  Module.Basis.mk (li_sub P _ B S i) (sp_sub P B S i)

noncomputable def sysEquiv (P Q : PM K m) (B : List (Interval m)) (S : BarSys P (fun _ => ⊤) B)
    (T : BarSys Q (fun _ => ⊤) B) (i : Fin m) : P.V i ≃ₗ[K] Q.V i :=
  (sysBasis P B S i).equiv (sysBasis Q B T i) (Equiv.refl _)

lemma sysEquiv_w (P Q : PM K m) (B : List (Interval m)) (S : BarSys P (fun _ => ⊤) B)
    (T : BarSys Q (fun _ => ⊤) B) (i : Fin m) (k : Fin B.length) :
    sysEquiv P Q B S T i (S.w k i) = T.w k i := by
  by_cases h : (B.get k).birth ≤ i.val ∧ i.val ≤ (B.get k).death
  · have h1 : S.w k i = sysBasis P B S i ⟨k, h⟩ := by rw [sysBasis, Module.Basis.mk_apply]
    have h2 : T.w k i = sysBasis Q B T i ⟨k, h⟩ := by rw [sysBasis, Module.Basis.mk_apply]
    rw [h1, h2, sysEquiv, Module.Basis.equiv_apply]
    rfl
  · rw [S.zero k i h, T.zero k i h, map_zero]

lemma sysEquiv_comm (P Q : PM K m) (B : List (Interval m)) (S : BarSys P (fun _ => ⊤) B)
    (T : BarSys Q (fun _ => ⊤) B) (i : ℕ) (hi : i + 1 < m) (x : P.V ⟨i, Nat.lt_of_succ_lt hi⟩) :
    sysEquiv P Q B S T ⟨i + 1, hi⟩ (P.f i hi x) =
      Q.f i hi (sysEquiv P Q B S T ⟨i, Nat.lt_of_succ_lt hi⟩ x) := by
  have : (sysEquiv P Q B S T ⟨i + 1, hi⟩).toLinearMap ∘ₗ P.f i hi =
      Q.f i hi ∘ₗ (sysEquiv P Q B S T ⟨i, Nat.lt_of_succ_lt hi⟩).toLinearMap := by
    apply (sysBasis P B S ⟨i, Nat.lt_of_succ_lt hi⟩).ext
    intro s
    have hb : sysBasis P B S ⟨i, Nat.lt_of_succ_lt hi⟩ s = S.w s.1 ⟨i, Nat.lt_of_succ_lt hi⟩ := by
      rw [sysBasis, Module.Basis.mk_apply]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hb, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      S.step s.1 i hi s.2.1, sysEquiv_w, sysEquiv_w, T.step s.1 i hi s.2.1]
  exact LinearMap.congr_fun this x

end Iso

section Conv
variable {K : Type} [Field K] (F : SimpleField K) (hadd : ∀ a b : K, a + b = F.add a b)
  (hmul : ∀ a b : K, a * b = F.mul a b)

def linOf {d₁ d₂ : ℕ} (L : LinMap F d₁ d₂) : (Fin d₁ → K) →ₗ[K] (Fin d₂ → K) where
  toFun := L.toFun
  map_add' u v := by
    funext j
    have h : u + v = fun i => F.add (u i) (v i) := funext fun i => by rw [Pi.add_apply, hadd]
    rw [h, L.map_add, Pi.add_apply, hadd]
  map_smul' c u := by
    funext j
    have h : c • u = fun i => F.mul c (u i) := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, hmul]
    rw [h, L.map_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hmul]

def linMapOf {d₁ d₂ : ℕ} (e : (Fin d₁ → K) →ₗ[K] (Fin d₂ → K)) : LinMap F d₁ d₂ where
  toFun := e
  map_add := fun u v j => by
    have h : (fun i => F.add (u i) (v i)) = u + v := funext fun i => by rw [Pi.add_apply, hadd]
    rw [h, map_add, Pi.add_apply, hadd]
  map_smul := fun c u j => by
    have h : (fun i => F.mul c (u i)) = c • u := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, hmul]
    rw [h, map_smul, Pi.smul_apply, smul_eq_mul, hmul]

def linIsoOf {d₁ d₂ : ℕ} (e : (Fin d₁ → K) ≃ₗ[K] (Fin d₂ → K)) : LinIso F d₁ d₂ where
  toMap := linMapOf F hadd hmul e.toLinearMap
  invMap := linMapOf F hadd hmul e.symm.toLinearMap
  left_inv := fun u => e.symm_apply_apply u
  right_inv := fun u => e.apply_symm_apply u

def equivOf {d₁ d₂ : ℕ} (L : LinIso F d₁ d₂) : (Fin d₁ → K) ≃ₗ[K] (Fin d₂ → K) :=
  { linOf F hadd hmul L.toMap with
    invFun := L.invMap.toFun
    left_inv := L.left_inv
    right_inv := L.right_inv }

def toPM {m : ℕ} (M : VecPers F m) : PM K m :=
  ⟨M.dim, fun i hi => linOf F hadd hmul (M.trans i hi)⟩

end Conv

section Lists

lemma findPosFin_some {α : Type} [DecidableEq α] : ∀ (l : List α) (x : α) (p : Fin l.length),
    findPosFin l x = some p → l.get p = x
  | [], x, p, h => by simp [findPosFin] at h
  | a :: as, x, p, h => by
    unfold findPosFin at h
    split_ifs at h with hax
    · cases h
      exact hax
    · cases hq : findPosFin as x with
      | none => rw [hq] at h; cases h
      | some q =>
        rw [hq] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact findPosFin_some as x q hq

lemma findPosFin_none {α : Type} [DecidableEq α] : ∀ (l : List α) (x : α),
    findPosFin l x = none → x ∉ l
  | [], x, _ => by simp
  | a :: as, x, h => by
    unfold findPosFin at h
    split_ifs at h with hax
    rw [Option.map_eq_none_iff] at h
    have := findPosFin_none as x h
    simp only [List.mem_cons, not_or]
    exact ⟨fun h' => hax h'.symm, this⟩

lemma findPosFin_get {α : Type} [DecidableEq α] : ∀ (l : List α), l.Nodup →
    ∀ q : Fin l.length, findPosFin l (l.get q) = some q
  | [], _, q => Fin.elim0 q
  | a :: as, hl, ⟨0, _⟩ => by
    unfold findPosFin
    exact if_pos (rfl : a = a)
  | a :: as, hl, ⟨q + 1, hq⟩ => by
    rw [List.nodup_cons] at hl
    unfold findPosFin
    have hne : a ≠ (a :: as).get ⟨q + 1, hq⟩ := by
      intro h
      apply hl.1
      rw [h]
      exact List.get_mem _ _
    rw [if_neg hne]
    have := findPosFin_get as hl.2 ⟨q, Nat.lt_of_succ_lt_succ hq⟩
    have e : (a :: as).get ⟨q + 1, hq⟩ = as.get ⟨q, Nat.lt_of_succ_lt_succ hq⟩ := rfl
    rw [e, this]
    rfl

lemma mem_active {m : ℕ} (B : List (Interval m)) (i : Fin m) (k : Fin B.length) :
    k ∈ activeBarIndices B i ↔ (B.get k).birth ≤ i.val ∧ i.val ≤ (B.get k).death := by
  simp [activeBarIndices, Interval.contains]

lemma nodup_active {m : ℕ} (B : List (Interval m)) (i : Fin m) :
    (activeBarIndices B i).Nodup :=
  (List.nodup_finRange _).filter _

end Lists

section Bar
variable {K : Type} [Field K] (F : SimpleField K) (hadd : ∀ a b : K, a + b = F.add a b)
  (hmul : ∀ a b : K, a * b = F.mul a b) (hzero : (0 : K) = F.zero)
variable {m : ℕ}

def barW (B : List (Interval m)) (k : Fin B.length) (i : Fin m) :
    Fin (activeBarIndices B i).length → K :=
  fun q => if (activeBarIndices B i).get q = k then 1 else 0

lemma barW_sum (B : List (Interval m)) (i : Fin m) (c : Fin B.length → K)
    (q : Fin (activeBarIndices B i).length) :
    (∑ k, c k • barW B k i) q = c ((activeBarIndices B i).get q) := by
  simp [Finset.sum_apply, barW]

lemma barW_zero (B : List (Interval m)) (k : Fin B.length) (i : Fin m)
    (hk : ¬ ((B.get k).birth ≤ i.val ∧ i.val ≤ (B.get k).death)) : barW (K := K) B k i = 0 := by
  funext q
  show (if (activeBarIndices B i).get q = k then (1 : K) else 0) = 0
  rw [if_neg]
  intro h
  apply hk
  rw [← mem_active, ← h]
  exact List.get_mem _ _

def barSys (B : List (Interval m)) :
    BarSys (toPM F hadd hmul (barcodePers F m B)) (fun _ => ⊤) B where
  w := barW B
  mem := fun _ _ => Submodule.mem_top
  zero := barW_zero B
  step := by
    intro k i hi hk
    by_cases hd : i ≤ (B.get k).death
    · funext q
      have hk1 : k ∈ activeBarIndices B ⟨i, Nat.lt_of_succ_lt hi⟩ :=
        (mem_active B _ k).2 ⟨hk, hd⟩
      show ((barcodePers F m B).trans i hi).toFun (barW B k ⟨i, Nat.lt_of_succ_lt hi⟩) q =
        barW B k ⟨i + 1, hi⟩ q
      dsimp only [barcodePers]
      split
      · rename_i p hp
        have := findPosFin_some _ _ p hp
        simp only [barW, this]
      · rename_i hp
        have := findPosFin_none _ _ hp
        simp only [barW]
        rw [if_neg, hzero]
        intro h
        rw [h] at this
        exact this hk1
    · rw [barW_zero B k ⟨i, Nat.lt_of_succ_lt hi⟩ (fun h => hd h.2),
        barW_zero B k ⟨i + 1, hi⟩ (fun h => hd (by have := h.2; simp only at this; omega))]
      exact map_zero _
  indep := by
    intro i c hc k hk
    have hk1 := (mem_active B i k).2 hk
    obtain ⟨q, hq⟩ := List.get_of_mem hk1
    have := congrFun hc q
    have h2 : c ((activeBarIndices B i).get q) = 0 := (barW_sum B i c q).symm.trans this
    rw [← hq]
    exact h2
  span := by
    intro i x _
    refine ⟨fun k => match findPosFin (activeBarIndices B i) k with
      | some p => x p
      | none => 0, ?_⟩
    funext q
    refine Eq.trans ?_ (barW_sum B i _ q).symm
    simp only [findPosFin_get _ (nodup_active B i) q]

theorem decomp_thm (hadd : ∀ a b : K, a + b = F.add a b) (hmul : ∀ a b : K, a * b = F.mul a b)
    (hzero : (0 : K) = F.zero) (M : VecPers F m) : ∃ B, Nonempty (VecPersIso M (barcodePers F m B)) := by
  obtain ⟨B, ⟨S⟩⟩ := exists_top (toPM F hadd hmul M)
  let T := barSys F hadd hmul hzero B
  refine ⟨B, ⟨⟨fun i => linIsoOf F hadd hmul (sysEquiv _ _ B S T i), ?_⟩⟩⟩
  intro i hi u
  exact sysEquiv_comm _ _ B S T i hi u

end Bar

section Rank
variable {K : Type} [Field K] {m : ℕ}

lemma psi_w (P : PM K m) (N : ∀ i, Submodule K (P.V i)) (B : List (Interval m))
    (S : BarSys P N B) (k : Fin B.length) (i : ℕ) (hi : i < m) (hk : (B.get k).birth ≤ i) :
    ∀ (j : ℕ) (hj : j < m), i ≤ j → psi P ⟨i, hi⟩ j hj (S.w k ⟨i, hi⟩) = S.w k ⟨j, hj⟩ := by
  intro j
  induction j with
  | zero =>
    intro hj h
    have : i = 0 := by omega
    subst this
    rw [psi_self]
  | succ j ih =>
    intro hj h
    rcases Nat.lt_or_ge j i with h' | h'
    · have : i = j + 1 := by omega
      subst this
      rw [psi_self]
    · rw [psi_succ P _ j hj h', ih _ h', S.step k j hj (by omega)]

lemma rank_eq (P : PM K m) (B : List (Interval m)) (S : BarSys P (fun _ => ⊤) B)
    (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m) (hij : i ≤ j) :
    Module.finrank K (LinearMap.range (psi P ⟨i, hi⟩ j hj)) =
      Fintype.card {k : Fin B.length // (B.get k).birth ≤ i ∧ j ≤ (B.get k).death} := by
  classical
  have hrange : LinearMap.range (psi P ⟨i, hi⟩ j hj) = Submodule.span K (Set.range
      (fun s : {k : Fin B.length // (B.get k).birth ≤ i ∧ j ≤ (B.get k).death} =>
        S.w s.1 ⟨j, hj⟩)) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      obtain ⟨c, rfl⟩ := S.span ⟨i, hi⟩ x Submodule.mem_top
      rw [map_sum]
      apply Submodule.sum_mem
      intro k _
      rw [map_smul]
      apply Submodule.smul_mem
      by_cases hb : (B.get k).birth ≤ i
      · rw [psi_w P _ B S k i hi hb j hj hij]
        by_cases hd : j ≤ (B.get k).death
        · exact Submodule.subset_span ⟨⟨k, hb, hd⟩, rfl⟩
        · rw [S.zero k ⟨j, hj⟩ (fun h => hd h.2)]; exact zero_mem _
      · rw [S.zero k ⟨i, hi⟩ (fun h => hb h.1), map_zero]; exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      exact ⟨S.w s.1 ⟨i, hi⟩, psi_w P _ B S s.1 i hi s.2.1 j hj hij⟩
  rw [hrange, finrank_span_eq_card]
  have hli := li_sub P _ B S ⟨j, hj⟩
  let f : {k : Fin B.length // (B.get k).birth ≤ i ∧ j ≤ (B.get k).death} →
      {k : Fin B.length // (B.get k).birth ≤ (⟨j, hj⟩ : Fin m).val ∧
        (⟨j, hj⟩ : Fin m).val ≤ (B.get k).death} := fun s => ⟨s.1, le_trans s.2.1 hij, s.2.2⟩
  have := hli.comp f (fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h')
  exact this

lemma card_countP (p : Interval m → Prop) [DecidablePred p] : ∀ B : List (Interval m),
    Fintype.card {k : Fin B.length // p (B.get k)} = B.countP (fun I => decide (p I))
  | [] => by simp
  | I :: B => by
    rw [List.countP_cons, ← card_countP p B, Fintype.card_subtype, Fintype.card_subtype,
      Finset.card_filter, Finset.card_filter]
    erw [Fin.sum_univ_succ]
    simp [add_comm]

lemma psi_transport (P Q : PM K m) (e : ∀ i, P.V i ≃ₗ[K] Q.V i)
    (he : ∀ (i : ℕ) (hi : i + 1 < m) (x : P.V ⟨i, Nat.lt_of_succ_lt hi⟩),
      e ⟨i + 1, hi⟩ (P.f i hi x) = Q.f i hi (e ⟨i, Nat.lt_of_succ_lt hi⟩ x))
    (i : ℕ) (hi : i < m) (x : P.V ⟨i, hi⟩) : ∀ (j : ℕ) (hj : j < m), i ≤ j →
    psi Q ⟨i, hi⟩ j hj (e ⟨i, hi⟩ x) = e ⟨j, hj⟩ (psi P ⟨i, hi⟩ j hj x) := by
  intro j
  induction j with
  | zero =>
    intro hj h
    have : i = 0 := by omega
    subst this
    rw [psi_self, psi_self]
  | succ j ih =>
    intro hj h
    rcases Nat.lt_or_ge j i with h' | h'
    · have : i = j + 1 := by omega
      subst this
      rw [psi_self, psi_self]
    · rw [psi_succ Q _ j hj h', psi_succ P _ j hj h', ih _ h', he]

lemma rank_transport (P Q : PM K m) (e : ∀ i, P.V i ≃ₗ[K] Q.V i)
    (he : ∀ (i : ℕ) (hi : i + 1 < m) (x : P.V ⟨i, Nat.lt_of_succ_lt hi⟩),
      e ⟨i + 1, hi⟩ (P.f i hi x) = Q.f i hi (e ⟨i, Nat.lt_of_succ_lt hi⟩ x))
    (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m) (hij : i ≤ j) :
    Module.finrank K (LinearMap.range (psi Q ⟨i, hi⟩ j hj)) =
      Module.finrank K (LinearMap.range (psi P ⟨i, hi⟩ j hj)) := by
  have : LinearMap.range (psi Q ⟨i, hi⟩ j hj) =
      (LinearMap.range (psi P ⟨i, hi⟩ j hj)).map (e ⟨j, hj⟩).toLinearMap := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨psi P ⟨i, hi⟩ j hj ((e ⟨i, hi⟩).symm x), ⟨_, rfl⟩, ?_⟩
      rw [LinearEquiv.coe_coe, ← psi_transport P Q e he i hi _ j hj hij,
        LinearEquiv.apply_symm_apply]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e ⟨i, hi⟩ x, psi_transport P Q e he i hi x j hj hij⟩
  rw [this, LinearEquiv.finrank_map_eq]

end Rank

section Count
variable {m : ℕ}

lemma interval_eq_iff (I J : Interval m) : I = J ↔ I.birth = J.birth ∧ I.death = J.death := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rcases I with ⟨a, b, _, _⟩
    rcases J with ⟨c, d, _, _⟩
    rintro ⟨h1, h2⟩
    simp only at h1 h2
    subst h1
    subst h2
    rfl

def cc (B : List (Interval m)) (a j : ℕ) : ℕ :=
  B.countP (fun I => decide (I.birth < a ∧ j ≤ I.death))

lemma count_formula (I : Interval m) : ∀ B : List (Interval m),
    (B.count I : ℤ) = cc B (I.birth + 1) I.death - cc B I.birth I.death
      - cc B (I.birth + 1) (I.death + 1) + cc B I.birth (I.death + 1)
  | [] => by simp [cc]
  | J :: B => by
    have ih := count_formula I B
    simp only [cc, List.count_cons, List.countP_cons] at ih ⊢
    push_cast
    rw [ih]
    have hJ : (J == I) = decide (J.birth = I.birth ∧ J.death = I.death) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, interval_eq_iff]
    rw [hJ]
    have := I.hle
    split_ifs <;> simp only [decide_eq_true_eq] at * <;> omega

end Count

section Uniq
variable {K : Type} [Field K] {m : ℕ}

theorem uniq_thm (F : SimpleField K) (hadd : ∀ a b : K, a + b = F.add a b)
    (hmul : ∀ a b : K, a * b = F.mul a b) (hzero : (0 : K) = F.zero)
    (B₁ B₂ : List (Interval m))
    (h : Nonempty (VecPersIso (barcodePers F m B₁) (barcodePers F m B₂))) (I : Interval m) :
    B₁.count I = B₂.count I := by
  classical
  obtain ⟨E⟩ := h
  let P := toPM F hadd hmul (barcodePers F m B₁)
  let Q := toPM F hadd hmul (barcodePers F m B₂)
  let e : ∀ i, P.V i ≃ₗ[K] Q.V i := fun i => equivOf F hadd hmul (E.iso i)
  have he : ∀ (i : ℕ) (hi : i + 1 < m) (x : P.V ⟨i, Nat.lt_of_succ_lt hi⟩),
      e ⟨i + 1, hi⟩ (P.f i hi x) = Q.f i hi (e ⟨i, Nat.lt_of_succ_lt hi⟩ x) :=
    fun i hi x => E.comm i hi x
  have hcnt : ∀ i j, i ≤ j → j < m →
      B₁.countP (fun J => decide (J.birth ≤ i ∧ j ≤ J.death)) =
        B₂.countP (fun J => decide (J.birth ≤ i ∧ j ≤ J.death)) := by
    intro i j hij hj
    rw [← card_countP (fun J : Interval m => J.birth ≤ i ∧ j ≤ J.death),
      ← card_countP (fun J : Interval m => J.birth ≤ i ∧ j ≤ J.death),
      ← rank_eq P B₁ (barSys F hadd hmul hzero B₁) i (by omega) j hj hij,
      ← rank_eq Q B₂ (barSys F hadd hmul hzero B₂) i (by omega) j hj hij,
      rank_transport P Q e he i (by omega) j hj hij]
  have hcc : ∀ a j, a ≤ j + 1 → cc B₁ a j = cc B₂ a j := by
    intro a j haj
    by_cases ha : a = 0
    · subst ha
      simp [cc]
    by_cases hj : j < m
    · have := hcnt (a - 1) j (by omega) hj
      unfold cc
      have e1 : ∀ B : List (Interval m), B.countP (fun I => decide (I.birth < a ∧ j ≤ I.death)) =
          B.countP (fun J => decide (J.birth ≤ a - 1 ∧ j ≤ J.death)) := by
        intro B
        apply List.countP_congr
        intro J _
        simp only [decide_eq_true_eq]
        omega
      rw [e1, e1]
      exact this
    · have h0 : ∀ B : List (Interval m), cc B a j = 0 := by
        intro B
        unfold cc
        rw [List.countP_eq_zero]
        intro J _
        have := J.hlt
        simp only [decide_eq_true_eq, not_and, not_le]
        omega
      rw [h0, h0]
  have hle := I.hle
  have h1 := count_formula I B₁
  have h2 := count_formula I B₂
  rw [hcc _ _ (by omega), hcc _ _ (by omega), hcc _ _ (by omega), hcc _ _ (by omega), ← h2] at h1
  exact_mod_cast h1

end Uniq
end OMA.X305W3

namespace OMA.X304W2B
open OMA.S_mo_393354

/-! Group part -/

lemma grpHom_one {G H : Type} {sG : SimpleGroup G} {sH : SimpleGroup H} (f : GrpHom sG sH) :
    f.toFun sG.one = sH.one := by
  have h := f.map_mul sG.one sG.one
  rw [sG.one_mul] at h
  have h2 := congrArg (sH.mul (sH.inv (f.toFun sG.one))) h
  rw [← sH.mul_assoc, sH.inv_mul_cancel, sH.one_mul] at h2
  exact h2.symm

def DIGrp {G : Type} (sG : SimpleGroup G) : Prop :=
  ∀ (P Q : Type) (sP : SimpleGroup P) (sQ : SimpleGroup Q), GrpIso sG (prodGroup sP sQ) →
    IsTrivialGrp sP ∨ IsTrivialGrp sQ

lemma indec_grp (M : GrpPers 2) (h0 : DIGrp (M.grp ⟨0, by omega⟩)) (h1 : DIGrp (M.grp ⟨1, by omega⟩))
    (hf : ∃ x : M.carrier ⟨0, by omega⟩, (M.trans 0 (by omega)).toFun x ≠ (M.grp ⟨1, by omega⟩).one) :
    IsIndecomposableGrp M := by
  obtain ⟨x0, hx0⟩ := hf
  refine ⟨fun ht => hx0 (ht _ _), fun P Q ⟨e⟩ => ?_⟩
  have hfz : (P.isTrivial ∨ Q.isTrivial) ∨
      ((IsTrivialGrp (P.grp ⟨0, by omega⟩) ∧ IsTrivialGrp (Q.grp ⟨1, by omega⟩)) ∨
       (IsTrivialGrp (Q.grp ⟨0, by omega⟩) ∧ IsTrivialGrp (P.grp ⟨1, by omega⟩))) := by
    rcases h0 _ _ _ _ (e.iso ⟨0, by omega⟩) with a | a <;>
    rcases h1 _ _ _ _ (e.iso ⟨1, by omega⟩) with b | b
    · left; left; intro i; match i with | ⟨0, _⟩ => exact a | ⟨1, _⟩ => exact b
    · right; left; exact ⟨a, b⟩
    · right; right; exact ⟨a, b⟩
    · left; right; intro i; match i with | ⟨0, _⟩ => exact a | ⟨1, _⟩ => exact b
  rcases hfz with h | h
  · exact h
  · exfalso
    apply hx0
    have hc := e.comm 0 (by omega) x0
    have hone : (e.iso ⟨1, by omega⟩).toHom.toFun ((M.trans 0 (by omega)).toFun x0) =
        (e.iso ⟨1, by omega⟩).toHom.toFun (M.grp ⟨1, by omega⟩).one := by
      rw [hc, grpHom_one]
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · apply Prod.ext
        · change (P.trans 0 _).toFun _ = (P.grp _).one
          rw [ha ((e.iso ⟨0, by omega⟩).toHom.toFun x0).1, grpHom_one]
        · exact hb _
      · apply Prod.ext
        · exact hb _
        · change (Q.trans 0 _).toFun _ = (Q.grp _).one
          rw [ha ((e.iso ⟨0, by omega⟩).toHom.toFun x0).2, grpHom_one]
    have := congrArg (e.iso ⟨1, by omega⟩).invHom.toFun hone
    rwa [(e.iso _).left_inv, (e.iso _).left_inv] at this


lemma not_triv_grp {G : Type} {s : SimpleGroup G} (h : ¬ IsTrivialGrp s) : ∃ x, x ≠ s.one := by
  by_contra h'
  push Not at h'
  exact h h'

lemma inv_inj_grp {G H : Type} {sG : SimpleGroup G} {sH : SimpleGroup H} (e : GrpIso sG sH)
    {u v : H} (h : e.invHom.toFun u = e.invHom.toFun v) : u = v := by
  have := congrArg e.toHom.toFun h
  rwa [e.right_inv, e.right_inv] at this

lemma di_c2 : DIGrp c2Group := by
  intro P Q sP sQ e
  by_contra hc
  push Not at hc
  obtain ⟨p, hp⟩ := not_triv_grp hc.1
  obtain ⟨q, hq⟩ := not_triv_grp hc.2
  have h1 : e.invHom.toFun (sP.one, sQ.one) ≠ e.invHom.toFun (p, sQ.one) := fun h =>
    hp (congrArg Prod.fst (inv_inj_grp e h)).symm
  have h2 : e.invHom.toFun (sP.one, sQ.one) ≠ e.invHom.toFun (sP.one, q) := fun h =>
    hq (congrArg Prod.snd (inv_inj_grp e h)).symm
  have h3 : e.invHom.toFun (p, sQ.one) ≠ e.invHom.toFun (sP.one, q) := fun h =>
    hp (congrArg Prod.fst (inv_inj_grp e h))
  revert h1 h2 h3
  generalize e.invHom.toFun (sP.one, sQ.one) = a
  generalize e.invHom.toFun (p, sQ.one) = b
  generalize e.invHom.toFun (sP.one, q) = c
  intro h1 h2 h3
  cases a <;> cases b <;> cases c <;> simp_all

lemma s3_fact : ∀ a b : S3, a ≠ s3Group.one → b ≠ s3Group.one → a ≠ b →
    s3Group.mul a b = s3Group.mul b a → b = s3Group.mul a a := by
  intro a b
  rcases a with ⟨ra, sa⟩; rcases b with ⟨rb, sb⟩
  cases ra <;> cases sa <;> cases rb <;> cases sb <;> decide

lemma di_s3 : DIGrp s3Group := by
  intro P Q sP sQ e
  by_contra hc
  push Not at hc
  obtain ⟨p, hp⟩ := not_triv_grp hc.1
  obtain ⟨q, hq⟩ := not_triv_grp hc.2
  have hone : e.invHom.toFun (sP.one, sQ.one) = s3Group.one := grpHom_one e.invHom
  have ha : e.invHom.toFun (p, sQ.one) ≠ s3Group.one := fun h =>
    hp (congrArg Prod.fst (inv_inj_grp e (h.trans hone.symm)))
  have hb : e.invHom.toFun (sP.one, q) ≠ s3Group.one := fun h =>
    hq (congrArg Prod.snd (inv_inj_grp e (h.trans hone.symm)))
  have hab : e.invHom.toFun (p, sQ.one) ≠ e.invHom.toFun (sP.one, q) := fun h =>
    hp (congrArg Prod.fst (inv_inj_grp e h))
  have hcomm : s3Group.mul (e.invHom.toFun (p, sQ.one)) (e.invHom.toFun (sP.one, q)) =
      s3Group.mul (e.invHom.toFun (sP.one, q)) (e.invHom.toFun (p, sQ.one)) := by
    rw [← e.invHom.map_mul, ← e.invHom.map_mul]
    congr 1
    change (sP.mul p sP.one, sQ.mul sQ.one q) = (sP.mul sP.one p, sQ.mul q sQ.one)
    rw [sP.mul_one, sP.one_mul, sQ.mul_one, sQ.one_mul]
  have := s3_fact _ _ ha hb hab hcomm
  rw [← e.invHom.map_mul] at this
  have h2 := congrArg Prod.snd (inv_inj_grp e this)
  change q = sQ.mul sQ.one sQ.one at h2
  rw [sQ.one_mul] at h2
  exact hq h2

lemma grp_part : (∃ a b : S3, s3Group.mul a b ≠ s3Group.mul b a) ∧
      IsIndecomposableGrp c2ToS3Pers ∧ ¬ IsIntervalGrp c2ToS3Pers := by
  refine ⟨⟨⟨.r1, false⟩, ⟨.r0, true⟩, by decide⟩, indec_grp _ di_c2 di_s3 ⟨true, by
    change (⟨Rot3.r0, true⟩ : S3) ≠ ⟨Rot3.r0, false⟩; decide⟩, ?_⟩
  rintro ⟨I, htriv, hiso⟩
  have hd : I.death = 1 := by
    have := I.hlt
    by_contra h
    have h0 : I.death = 0 := by omega
    have := htriv ⟨1, by norm_num⟩ (by simp [Interval.contains, h0])
    have h1 := this ⟨.r1, false⟩
    change (⟨Rot3.r1, false⟩ : S3) = ⟨Rot3.r0, false⟩ at h1
    exact absurd h1 (by decide)
  have hb : I.birth = 0 := by
    have := I.hle
    by_contra h
    have := htriv ⟨0, by norm_num⟩ (by simp [Interval.contains]; omega)
    have h1 := this true
    change true = false at h1
    exact absurd h1 (by decide)
  obtain ⟨x, hx⟩ := (hiso 0 (by omega) (by omega) (by omega)).2 ⟨.r1, false⟩
  change (⟨Rot3.r0, x⟩ : S3) = ⟨Rot3.r1, false⟩ at hx
  cases x <;> exact absurd hx (by decide)


/-! Abelian part -/

lemma abHom_zero {G H : Type} {sG : SimpleAbGroup G} {sH : SimpleAbGroup H} (f : AbHom sG sH) :
    f.toFun sG.zero = sH.zero := by
  have h := f.map_add sG.zero sG.zero
  rw [sG.zero_add] at h
  have h2 := congrArg (sH.add (sH.neg (f.toFun sG.zero))) h
  rw [← sH.add_assoc, sH.neg_add_cancel, sH.zero_add] at h2
  exact h2.symm

def DIAb {G : Type} (sG : SimpleAbGroup G) : Prop :=
  ∀ (P Q : Type) (sP : SimpleAbGroup P) (sQ : SimpleAbGroup Q), AbIso sG (prodAbGroup sP sQ) →
    IsTrivialAb sP ∨ IsTrivialAb sQ

lemma indec_ab (M : AbPers 2) (h0 : DIAb (M.ab ⟨0, by omega⟩)) (h1 : DIAb (M.ab ⟨1, by omega⟩))
    (hf : ∃ x : M.carrier ⟨0, by omega⟩, (M.trans 0 (by omega)).toFun x ≠ (M.ab ⟨1, by omega⟩).zero) :
    IsIndecomposableAb M := by
  obtain ⟨x0, hx0⟩ := hf
  refine ⟨fun ht => hx0 (ht _ _), fun P Q ⟨e⟩ => ?_⟩
  have hfz : (P.isTrivial ∨ Q.isTrivial) ∨
      ((IsTrivialAb (P.ab ⟨0, by omega⟩) ∧ IsTrivialAb (Q.ab ⟨1, by omega⟩)) ∨
       (IsTrivialAb (Q.ab ⟨0, by omega⟩) ∧ IsTrivialAb (P.ab ⟨1, by omega⟩))) := by
    rcases h0 _ _ _ _ (e.iso ⟨0, by omega⟩) with a | a <;>
    rcases h1 _ _ _ _ (e.iso ⟨1, by omega⟩) with b | b
    · left; left; intro i; match i with | ⟨0, _⟩ => exact a | ⟨1, _⟩ => exact b
    · right; left; exact ⟨a, b⟩
    · right; right; exact ⟨a, b⟩
    · left; right; intro i; match i with | ⟨0, _⟩ => exact a | ⟨1, _⟩ => exact b
  rcases hfz with h | h
  · exact h
  · exfalso
    apply hx0
    have hc := e.comm 0 (by omega) x0
    have hone : (e.iso ⟨1, by omega⟩).toHom.toFun ((M.trans 0 (by omega)).toFun x0) =
        (e.iso ⟨1, by omega⟩).toHom.toFun (M.ab ⟨1, by omega⟩).zero := by
      rw [hc, abHom_zero]
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · apply Prod.ext
        · change (P.trans 0 _).toFun _ = (P.ab _).zero
          rw [ha ((e.iso ⟨0, by omega⟩).toHom.toFun x0).1, abHom_zero]
        · exact hb _
      · apply Prod.ext
        · exact hb _
        · change (Q.trans 0 _).toFun _ = (Q.ab _).zero
          rw [ha ((e.iso ⟨0, by omega⟩).toHom.toFun x0).2, abHom_zero]
    have := congrArg (e.iso ⟨1, by omega⟩).invHom.toFun hone
    rwa [(e.iso _).left_inv, (e.iso _).left_inv] at this

lemma not_triv_ab {G : Type} {s : SimpleAbGroup G} (h : ¬ IsTrivialAb s) : ∃ x, x ≠ s.zero := by
  by_contra h'
  push Not at h'
  exact h h'

lemma inv_inj_ab {G H : Type} {sG : SimpleAbGroup G} {sH : SimpleAbGroup H} (e : AbIso sG sH)
    {u v : H} (h : e.invHom.toFun u = e.invHom.toFun v) : u = v := by
  have := congrArg e.toHom.toFun h
  rwa [e.right_inv, e.right_inv] at this

def nsm {G : Type} (s : SimpleAbGroup G) : ℕ → G → G
  | 0, _ => s.zero
  | n + 1, x => s.add (nsm s n x) x

lemma nsm_hom {G H : Type} {sG : SimpleAbGroup G} {sH : SimpleAbGroup H} (f : AbHom sG sH)
    (n : ℕ) (x : G) : f.toFun (nsm sG n x) = nsm sH n (f.toFun x) := by
  induction n with
  | zero => exact abHom_zero f
  | succ n ih => simp only [nsm]; rw [f.map_add, ih]

lemma nsm_int (n : ℕ) (x : ℤ) : nsm intAbGroup n x = n * x := by
  induction n with
  | zero => simp [nsm, intAbGroup]
  | succ n ih =>
    simp only [nsm]; rw [ih]; change (n : ℤ) * x + x = _; push_cast; ring

lemma nsm_prod {G H : Type} (sG : SimpleAbGroup G) (sH : SimpleAbGroup H) (n : ℕ) (u : G)
    (v : H) : nsm (prodAbGroup sG sH) n (u, v) = (nsm sG n u, nsm sH n v) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nsm]; rw [ih]; rfl

lemma nsm_zero {G : Type} (s : SimpleAbGroup G) (n : ℕ) : nsm s n s.zero = s.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nsm]; rw [ih, s.zero_add]

lemma di_int : DIAb intAbGroup := by
  intro P Q sP sQ e
  by_contra hc
  push Not at hc
  obtain ⟨p, hp⟩ := not_triv_ab hc.1
  obtain ⟨q, hq⟩ := not_triv_ab hc.2
  set ψ := e.invHom
  have hz : ψ.toFun (sP.zero, sQ.zero) = 0 := abHom_zero ψ
  have ha : ψ.toFun (p, sQ.zero) ≠ 0 := fun h =>
    hp (congrArg Prod.fst (inv_inj_ab e (h.trans hz.symm)))
  have hb : ψ.toFun (sP.zero, q) ≠ 0 := fun h =>
    hq (congrArg Prod.snd (inv_inj_ab e (h.trans hz.symm)))
  set a := ψ.toFun (p, sQ.zero)
  set b := ψ.toFun (sP.zero, q)
  have e1 : ψ.toFun (nsm sP b.natAbs p, sQ.zero) = (b.natAbs : ℤ) * a := by
    rw [← nsm_int, ← nsm_hom, nsm_prod, nsm_zero]
  have e2 : ψ.toFun (sP.zero, nsm sQ a.natAbs q) = (a.natAbs : ℤ) * b := by
    rw [← nsm_int, ← nsm_hom, nsm_prod, nsm_zero]
  have hne : (b.natAbs : ℤ) * a ≠ 0 := mul_ne_zero (by simpa using hb) ha
  have key : (b.natAbs : ℤ) * a = (a.natAbs : ℤ) * b ∨ (b.natAbs : ℤ) * a + (a.natAbs : ℤ) * b = 0 := by
    simp only [Int.natCast_natAbs]
    rcases le_or_gt 0 a with h1 | h1 <;> rcases le_or_gt 0 b with h2 | h2
    · left; rw [abs_of_nonneg h1, abs_of_nonneg h2]; ring
    · right; rw [abs_of_nonneg h1, abs_of_neg h2]; ring
    · right; rw [abs_of_neg h1, abs_of_nonneg h2]; ring
    · left; rw [abs_of_neg h1, abs_of_neg h2]; ring
  rcases key with k | k
  · rw [← e1, ← e2] at k
    have := congrArg Prod.fst (inv_inj_ab e k)
    simp only at this
    rw [this, hz] at e1
    exact hne e1.symm
  · have hs : ψ.toFun (nsm sP b.natAbs p, nsm sQ a.natAbs q) = 0 := by
      have : (nsm sP b.natAbs p, nsm sQ a.natAbs q) =
          (prodAbGroup sP sQ).add (nsm sP b.natAbs p, sQ.zero) (sP.zero, nsm sQ a.natAbs q) := by
        change _ = (sP.add _ sP.zero, sQ.add sQ.zero _)
        rw [sQ.zero_add, sP.add_comm, sP.zero_add]
      rw [this, ψ.map_add, e1, e2]
      exact k
    have := congrArg Prod.fst (inv_inj_ab e (hs.trans hz.symm))
    simp only at this
    rw [this, hz] at e1
    exact hne e1.symm


lemma di_z2 : DIAb (zmodAbGroup 2 (by decide)) := by
  intro P Q sP sQ e
  by_contra hc
  push Not at hc
  obtain ⟨p, hp⟩ := not_triv_ab hc.1
  obtain ⟨q, hq⟩ := not_triv_ab hc.2
  have h1 : e.invHom.toFun (sP.zero, sQ.zero) ≠ e.invHom.toFun (p, sQ.zero) := fun h =>
    hp (congrArg Prod.fst (inv_inj_ab e h)).symm
  have h2 : e.invHom.toFun (sP.zero, sQ.zero) ≠ e.invHom.toFun (sP.zero, q) := fun h =>
    hq (congrArg Prod.snd (inv_inj_ab e h)).symm
  have h3 : e.invHom.toFun (p, sQ.zero) ≠ e.invHom.toFun (sP.zero, q) := fun h =>
    hp (congrArg Prod.fst (inv_inj_ab e h))
  revert h1 h2 h3
  generalize e.invHom.toFun (sP.zero, sQ.zero) = a
  generalize e.invHom.toFun (p, sQ.zero) = b
  generalize e.invHom.toFun (sP.zero, q) = c
  intro h1 h2 h3
  have := a.isLt; have := b.isLt; have := c.isLt
  simp only [ne_eq, Fin.ext_iff] at h1 h2 h3
  omega

lemma add_self_eq_self {G : Type} (s : SimpleAbGroup G) (x : G) (h : s.add x x = x) : x = s.zero := by
  have h2 := congrArg (s.add (s.neg x)) h
  rw [← s.add_assoc, s.neg_add_cancel, s.zero_add] at h2
  exact h2

lemma di_z4 : DIAb (zmodAbGroup 4 (by decide)) := by
  intro P Q sP sQ e
  by_contra hc
  push Not at hc
  obtain ⟨p, hp⟩ := not_triv_ab hc.1
  obtain ⟨q, hq⟩ := not_triv_ab hc.2
  set ψ := e.invHom
  have four : ∀ z : P × Q, z = (sP.zero, sQ.zero) ∨ z = (p, sQ.zero) ∨ z = (sP.zero, q) ∨
      z = (p, q) := by
    intro z
    by_contra hz
    push Not at hz
    obtain ⟨n0, n1, n2, n3⟩ := hz
    have d : ∀ u v : P × Q, u ≠ v → (ψ.toFun u).val ≠ (ψ.toFun v).val := fun u v huv h =>
      huv (inv_inj_ab e (Fin.ext h))
    have d01 := d (sP.zero, sQ.zero) (p, sQ.zero) (fun h => hp (congrArg Prod.fst h).symm)
    have d02 := d (sP.zero, sQ.zero) (sP.zero, q) (fun h => hq (congrArg Prod.snd h).symm)
    have d03 := d (sP.zero, sQ.zero) (p, q) (fun h => hp (congrArg Prod.fst h).symm)
    have d12 := d (p, sQ.zero) (sP.zero, q) (fun h => hp (congrArg Prod.fst h))
    have d13 := d (p, sQ.zero) (p, q) (fun h => hq (congrArg Prod.snd h).symm)
    have d23 := d (sP.zero, q) (p, q) (fun h => hp (congrArg Prod.fst h).symm)
    have z0 := d z _ n0
    have z1 := d z _ n1
    have z2 := d z _ n2
    have z3 := d z _ n3
    have := (ψ.toFun z).isLt
    have := (ψ.toFun (sP.zero, sQ.zero)).isLt
    have := (ψ.toFun (p, sQ.zero)).isLt
    have := (ψ.toFun (sP.zero, q)).isLt
    have := (ψ.toFun (p, q)).isLt
    omega
  have hpp : sP.add p p = sP.zero := by
    rcases four (sP.add p p, sQ.zero) with h | h | h | h
    · exact congrArg Prod.fst h
    · exact absurd (add_self_eq_self sP p (congrArg Prod.fst h)) hp
    · exact absurd (congrArg Prod.snd h).symm hq
    · exact absurd (congrArg Prod.snd h).symm hq
  have hqq : sQ.add q q = sQ.zero := by
    rcases four (sP.zero, sQ.add q q) with h | h | h | h
    · exact congrArg Prod.snd h
    · exact absurd (congrArg Prod.fst h).symm hp
    · exact absurd (add_self_eq_self sQ q (congrArg Prod.snd h)) hq
    · exact absurd (congrArg Prod.fst h).symm hp
  have hall : ∀ z : P × Q, (prodAbGroup sP sQ).add z z = (sP.zero, sQ.zero) := by
    intro z
    rcases four z with h | h | h | h <;> subst h <;>
      simp only [prodAbGroup, hpp, hqq, sP.zero_add, sQ.zero_add]
  have h1 := hall (e.toHom.toFun ⟨1, by decide⟩)
  rw [← e.toHom.map_add] at h1
  have h0 : e.toHom.toFun (zmodAbGroup 4 (by decide)).zero = (sP.zero, sQ.zero) := abHom_zero e.toHom
  rw [← h0] at h1
  have h2 := congrArg e.invHom.toFun h1
  rw [e.left_inv, e.left_inv] at h2
  exact absurd h2 (by decide)


def RegularAb (M : AbPers 2) : Prop :=
  ∃ g : AbHom (M.ab ⟨1, by omega⟩) (M.ab ⟨0, by omega⟩),
    ∀ x : M.carrier ⟨0, by omega⟩, (M.trans 0 (by omega)).toFun (g.toFun ((M.trans 0 (by omega)).toFun x)) =
      (M.trans 0 (by omega)).toFun x

lemma regular_of_interval (M : AbPers 2) (h : IsIntervalAb M) : RegularAb M := by
  classical
  obtain ⟨I, htriv, hiso⟩ := h
  by_cases h0 : I.contains ⟨0, by omega⟩ = false
  · have t0 := htriv _ h0
    refine ⟨⟨fun _ => (M.ab ⟨0, by omega⟩).zero, fun a b => ((M.ab _).zero_add _).symm⟩, ?_⟩
    intro x
    rw [t0 x]
  by_cases h1 : I.contains ⟨1, by omega⟩ = false
  · have t1 := htriv _ h1
    refine ⟨⟨fun _ => (M.ab ⟨0, by omega⟩).zero, fun a b => ((M.ab _).zero_add _).symm⟩, ?_⟩
    intro x
    exact (t1 _).trans (t1 _).symm
  simp only [Interval.contains, decide_eq_false_iff_not, not_not] at h0 h1
  obtain ⟨hinj, hsurj⟩ := hiso 0 (by omega) (by omega) (by omega)
  let f := M.trans 0 (by omega)
  choose g hg using hsurj
  refine ⟨⟨g, fun a b => hinj _ _ ?_⟩, fun x => ?_⟩
  · rw [hg, (M.trans 0 _).map_add, hg, hg]
  · exact hg _

lemma regular_zero : RegularAb (AbPers.zero 2) :=
  ⟨⟨fun _ => PUnit.unit, fun _ _ => rfl⟩, fun _ => rfl⟩

lemma regular_sum (M N : AbPers 2) (hM : RegularAb M) (hN : RegularAb N) :
    RegularAb (AbPers.directSum M N) := by
  obtain ⟨g1, h1⟩ := hM
  obtain ⟨g2, h2⟩ := hN
  refine ⟨⟨fun y => (g1.toFun y.1, g2.toFun y.2), fun a b => Prod.ext (g1.map_add _ _)
    (g2.map_add _ _)⟩, fun x => Prod.ext (h1 x.1) (h2 x.2)⟩

lemma regular_list (L : List (AbPers 2)) (hL : ∀ M ∈ L, IsIntervalAb M) :
    RegularAb (AbPers.directSumList L) := by
  induction L with
  | nil => exact regular_zero
  | cons M Ms ih =>
    exact regular_sum _ _ (regular_of_interval M (hL M List.mem_cons_self))
      (ih fun N hN => hL N (List.mem_cons_of_mem _ hN))

lemma regular_iso (M N : AbPers 2) (e : AbPersIso M N) (hN : RegularAb N) : RegularAb M := by
  obtain ⟨g, hg⟩ := hN
  let e0 := e.iso ⟨0, by omega⟩
  let e1 := e.iso ⟨1, by omega⟩
  refine ⟨⟨fun y => e0.invHom.toFun (g.toFun (e1.toHom.toFun y)), fun a b => by
    rw [e1.toHom.map_add, g.map_add, e0.invHom.map_add]⟩, fun x => ?_⟩
  have hinj : ∀ u v, e1.toHom.toFun u = e1.toHom.toFun v → u = v := fun u v h => by
    have := congrArg e1.invHom.toFun h
    rwa [e1.left_inv, e1.left_inv] at this
  apply hinj
  change e1.toHom.toFun ((M.trans 0 _).toFun (e0.invHom.toFun _)) = _
  rw [e.comm 0 (by omega), e.comm 0 (by omega)]
  change (N.trans 0 _).toFun (e0.toHom.toFun (e0.invHom.toFun _)) = _
  rw [e0.right_inv]
  exact hg _

lemma not_regular_mul (p : ℕ) (hp : 2 ≤ p) : ¬ RegularAb (mulNatPers p) := by
  rintro ⟨g, hg⟩
  let g' : ℤ → ℤ := g.toFun
  have h : (p : ℤ) * g' ((p : ℤ) * 1) = (p : ℤ) * 1 :=
    hg (show (mulNatPers p).carrier ⟨0, by omega⟩ from (1 : ℤ))
  have h2 : g' ((p : ℤ) * 1) = 1 := by
    have hp0 : (p : ℤ) ≠ 0 := by omega
    exact mul_left_cancel₀ hp0 h
  have h3 : g' (nsm intAbGroup p 1) = nsm intAbGroup p (g' 1) := nsm_hom g p _
  rw [nsm_int, nsm_int, h2] at h3
  have : (p : ℤ) ∣ 1 := ⟨_, h3⟩
  have := Int.eq_one_of_dvd_one (by omega) this
  omega

lemma not_regular_z24 : ¬ RegularAb z2ToZ4Pers := by
  rintro ⟨g, hg⟩
  have h := hg ⟨1, by decide⟩
  have h2 : g.toFun ⟨2, by decide⟩ = ⟨0, by decide⟩ := by
    have := g.map_add ⟨1, by decide⟩ ⟨1, by decide⟩
    change g.toFun ⟨2, by decide⟩ = _ at this
    rw [this]
    generalize g.toFun ⟨1, by decide⟩ = a
    apply Fin.ext
    change (a.val + a.val) % 2 = 0
    omega
  change (z2ToZ4Pers.trans 0 (by omega)).toFun (g.toFun ⟨2, by decide⟩) =
    (⟨2, by decide⟩ : Fin 4) at h
  rw [h2] at h
  change (⟨(2 * 0) % 4, by decide⟩ : Fin 4) = ⟨2, by decide⟩ at h
  exact absurd h (by decide)


lemma mul_part (p : ℕ) (hp : 2 ≤ p) : IsIndecomposableAb (mulNatPers p) ∧
      ¬ IsIntervalAb (mulNatPers p) ∧
      ∀ L : List (AbPers 2), (∀ M ∈ L, IsIntervalAb M) →
        ¬ Nonempty (AbPersIso (mulNatPers p) (AbPers.directSumList L)) := by
  refine ⟨indec_ab _ di_int di_int ⟨(1 : ℤ), ?_⟩, ?_, fun L hL ⟨e⟩ =>
    not_regular_mul p hp (regular_iso _ _ e (regular_list L hL))⟩
  · change (p : ℤ) * 1 ≠ 0
    omega
  · rintro ⟨I, htriv, hiso⟩
    have hd : I.death = 1 := by
      have := I.hlt
      by_contra h
      have h0 : I.death = 0 := by omega
      have := htriv ⟨1, by norm_num⟩ (by simp [Interval.contains, h0])
      have h1 : (1 : ℤ) = 0 := this (1 : ℤ)
      omega
    have hb : I.birth = 0 := by
      have := I.hle
      by_contra h
      have := htriv ⟨0, by norm_num⟩ (by simp [Interval.contains]; omega)
      have h1 : (1 : ℤ) = 0 := this (1 : ℤ)
      omega
    obtain ⟨x, hx⟩ := (hiso 0 (by omega) (by omega) (by omega)).2 (show (mulNatPers p).carrier
      ⟨1, by omega⟩ from (1 : ℤ))
    let x' : ℤ := x
    have hx' : (p : ℤ) * x' = 1 := hx
    have : (p : ℤ) ∣ 1 := ⟨_, hx'.symm⟩
    have := Int.eq_one_of_dvd_one (by omega) this
    omega

lemma z24_part : IsIndecomposableAb z2ToZ4Pers ∧
      ¬ IsIntervalAb z2ToZ4Pers ∧
      ∀ L : List (AbPers 2), (∀ M ∈ L, IsIntervalAb M) →
        ¬ Nonempty (AbPersIso z2ToZ4Pers (AbPers.directSumList L)) := by
  refine ⟨indec_ab _ di_z2 di_z4 ⟨(⟨1, by decide⟩ : Fin 2), ?_⟩, ?_, fun L hL ⟨e⟩ =>
    not_regular_z24 (regular_iso _ _ e (regular_list L hL))⟩
  · change (⟨(2 * 1) % 4, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩
    decide
  · rintro ⟨I, htriv, hiso⟩
    have hd : I.death = 1 := by
      have := I.hlt
      by_contra h
      have h0 : I.death = 0 := by omega
      have := htriv ⟨1, by norm_num⟩ (by simp [Interval.contains, h0])
      have h1 : (⟨1, by decide⟩ : Fin 4) = ⟨0, by decide⟩ := this ⟨1, by decide⟩
      exact absurd h1 (by decide)
    have hb : I.birth = 0 := by
      have := I.hle
      by_contra h
      have := htriv ⟨0, by norm_num⟩ (by simp [Interval.contains]; omega)
      have h1 : (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ := this ⟨1, by decide⟩
      exact absurd h1 (by decide)
    obtain ⟨x, hx⟩ := (hiso 0 (by omega) (by omega) (by omega)).2
      (show z2ToZ4Pers.carrier ⟨1, by omega⟩ from (⟨1, by decide⟩ : Fin 4))
    have hx' : (⟨(2 * x.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨1, by decide⟩ := hx
    have := congrArg Fin.val hx'
    simp only at this
    omega

def scaleIso (c : ℚ) (hc : c ≠ 0) : LinIso ratField 1 1 where
  toMap := { toFun := fun u j => c * u j
             map_add := fun u v j => by
               change c * (u j + v j) = c * u j + c * v j
               ring
             map_smul := fun a u j => by
               change c * (a * u j) = a * (c * u j)
               ring }
  invMap := { toFun := fun u j => c⁻¹ * u j
              map_add := fun u v j => by
                change c⁻¹ * (u j + v j) = c⁻¹ * u j + c⁻¹ * v j
                ring
              map_smul := fun a u j => by
                change c⁻¹ * (a * u j) = a * (c⁻¹ * u j)
                ring }
  left_inv := fun u => by
    funext j
    change c⁻¹ * (c * u j) = u j
    field_simp
  right_inv := fun u => by
    funext j
    change c * (c⁻¹ * u j) = u j
    field_simp

lemma rat_part (p : ℕ) (hp : 2 ≤ p) :
    Nonempty (VecPersIso (ratMulNatPers p)
      (barcodePers ratField 2 [⟨0, 1, Nat.zero_le 1, by decide⟩])) := by
  have hp0 : (p : ℚ) ≠ 0 := by norm_cast; omega
  refine ⟨⟨fun i => match i with
    | ⟨0, _⟩ => scaleIso (p : ℚ) hp0
    | ⟨1, _⟩ => scaleIso 1 one_ne_zero, ?_⟩⟩
  intro i hi u
  match i, hi with
  | 0, _ =>
    funext ⟨j, hj⟩
    have hj' : j < 1 := hj
    obtain rfl : j = 0 := by omega
    change (1 : ℚ) * _ = _
    rw [one_mul]
    rfl

end OMA.X304W2B

theorem OMA.solution : type_of% @OMA.S_mo_393354.main := by
  refine ⟨?_, ?_, OMA.X304W2B.mul_part, OMA.X304W2B.z24_part, OMA.X304W2B.rat_part,
    OMA.X304W2B.grp_part⟩
  · intro K F m M
    letI := OMA.X305W3.sfField F
    exact OMA.X305W3.decomp_thm F (fun _ _ => rfl) (fun _ _ => rfl) rfl M
  · intro K F m B₁ B₂ h I
    letI := OMA.X305W3.sfField F
    exact OMA.X305W3.uniq_thm F (fun _ _ => rfl) (fun _ _ => rfl) rfl B₁ B₂ h I
