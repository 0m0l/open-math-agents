import OMAStatements.S_mo_271970
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_271970

namespace OMA.S271970

theorem finSumInt_eq : ∀ {k : Nat} (f : Fin k → Int), finSumInt f = ∑ i, f i
  | 0, _ => by simp [finSumInt]
  | k + 1, f => by
    rw [Fin.sum_univ_castSucc, ← finSumInt_eq]
    rfl

theorem finAny_iff : ∀ {m : Nat} (p : Fin m → Bool), finAny p = true ↔ ∃ g, p g = true
  | 0, p => by simp [finAny]
  | m + 1, p => by
    rw [finAny, Bool.or_eq_true, finAny_iff]
    constructor
    · rintro (⟨g, hg⟩ | h)
      · exact ⟨_, hg⟩
      · exact ⟨_, h⟩
    · rintro ⟨g, hg⟩
      induction g using Fin.lastCases with
      | last => exact Or.inr hg
      | cast i => exact Or.inl ⟨i, hg⟩

theorem linComb_eq {k n : Nat} (v : Fin k → Fin n → Int) (c : Fin k → Int) :
    linComb v c = ∑ j, c j • v j := by
  funext t
  simp [linComb, finSumInt_eq, Finset.sum_apply]

theorem dot_eq {n : Nat} (χ v : Fin n → Int) : dot χ v = ∑ i, χ i * v i := finSumInt_eq _

theorem dot_linComb {k n : Nat} (χ : Fin n → Int) (v : Fin k → Fin n → Int) (c : Fin k → Int) :
    dot χ (linComb v c) = ∑ j, c j * dot χ (v j) := by
  simp only [dot_eq, linComb, finSumInt_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

theorem dot_add_left {n : Nat} (a b v : Fin n → Int) :
    dot (vecAdd a b) v = dot a v + dot b v := by
  simp only [dot_eq, vecAdd, add_mul, Finset.sum_add_distrib]

theorem dot_scale_right {n : Nat} (a v : Fin n → Int) (c : Int) :
    dot a (vecScale c v) = c * dot a v := by
  simp only [dot_eq, vecScale, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem linComb_add {k n : Nat} (v : Fin k → Fin n → Int) (c c' : Fin k → Int) :
    linComb v c + linComb v c' = linComb v (c + c') := by
  simp only [linComb_eq, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem linComb_sub {k n : Nat} (v : Fin k → Fin n → Int) (c c' : Fin k → Int) :
    linComb v c - linComb v c' = linComb v (c - c') := by
  simp only [linComb_eq, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem mul_inv' (G : FinGaloisGroup) (g : Fin G.m) : G.mul g (G.inv g) = G.one := by
  calc G.mul g (G.inv g)
      = G.mul (G.mul (G.inv (G.inv g)) (G.inv g)) (G.mul g (G.inv g)) := by
        rw [G.inv_mul, G.one_mul]
    _ = G.mul (G.inv (G.inv g)) (G.mul (G.mul (G.inv g) g) (G.inv g)) := by
        simp only [G.mul_assoc]
    _ = G.one := by rw [G.inv_mul, G.one_mul, G.inv_mul]

theorem mul_one' (G : FinGaloisGroup) (g : Fin G.m) : G.mul g G.one = g := by
  rw [← G.inv_mul g, ← G.mul_assoc, mul_inv', G.one_mul]

def leftMul (G : FinGaloisGroup) (h : Fin G.m) : Fin G.m ≃ Fin G.m where
  toFun := G.mul h
  invFun := G.mul (G.inv h)
  left_inv x := by
    show G.mul (G.inv h) (G.mul h x) = x
    rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  right_inv x := by
    show G.mul h (G.mul (G.inv h) x) = x
    rw [← G.mul_assoc, mul_inv', G.one_mul]

section
variable {G : FinGaloisGroup} {n r : Nat} (D : QuasiSplitRootDatum G n r)

theorem perm_inv_perm (g : Fin G.m) (i : Fin r) : D.perm (G.inv g) (D.perm g i) = i := by
  rw [← D.perm_mul, G.inv_mul, D.perm_one]

theorem perm_perm_inv (g : Fin G.m) (i : Fin r) : D.perm g (D.perm (G.inv g) i) = i := by
  rw [← D.perm_mul, mul_inv', D.perm_one]

def permEquiv (g : Fin G.m) : Fin r ≃ Fin r where
  toFun := D.perm g
  invFun := D.perm (G.inv g)
  left_inv i := perm_inv_perm D g i
  right_inv i := perm_perm_inv D g i

def actHom (g : Fin G.m) : (Fin n → Int) →+ (Fin n → Int) :=
  AddMonoidHom.mk' (D.act g) (fun u v => D.act_add g u v)

theorem act_sub (g : Fin G.m) (u v : Fin n → Int) : D.act g (u - v) = D.act g u - D.act g v :=
  map_sub (actHom D g) u v

theorem act_smul (g : Fin G.m) (c : Int) (u : Fin n → Int) : D.act g (c • u) = c • D.act g u :=
  map_zsmul (actHom D g) c u

theorem act_linComb (g : Fin G.m) (c : Fin r → Int) :
    D.act g (linComb D.coroot c) = linComb D.coroot (fun j => c (D.perm (G.inv g) j)) := by
  rw [linComb_eq, linComb_eq]
  change actHom D g (∑ j, c j • D.coroot j) = _
  rw [map_sum]
  simp only [map_zsmul]
  change ∑ j, c j • D.act g (D.coroot j) = _
  simp only [D.act_coroot]
  rw [← Equiv.sum_comp (permEquiv D g) (fun j => c (D.perm (G.inv g) j) • D.coroot j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  show c j • D.coroot (D.perm g j) = c (D.perm (G.inv g) (D.perm g j)) • D.coroot (D.perm g j)
  rw [perm_inv_perm]

theorem coef_unique (c c' : Fin r → Int) (h : linComb D.coroot c = linComb D.coroot c') :
    c = c' := by
  have h2 : linComb D.coroot (c - c') = zeroVec n := by
    rw [← linComb_sub, h, sub_self]; rfl
  funext i
  have := D.coroot_indep _ h2 i
  simp only [Pi.sub_apply] at this
  linarith

def orb (i j : Fin r) : Prop := sameOrbitBool D.perm i j = true

instance orbDec (i j : Fin r) : Decidable (orb D i j) := by
  unfold orb; infer_instance

theorem orb_iff (i j : Fin r) : orb D i j ↔ ∃ g, D.perm g i = j := by
  unfold orb sameOrbitBool
  rw [finAny_iff]
  simp only [beq_iff_eq]

theorem orb_refl (i : Fin r) : orb D i i := (orb_iff D i i).2 ⟨G.one, D.perm_one i⟩

theorem orb_symm {i j : Fin r} (h : orb D i j) : orb D j i := by
  obtain ⟨g, hg⟩ := (orb_iff D i j).1 h
  exact (orb_iff D j i).2 ⟨G.inv g, by rw [← hg, perm_inv_perm]⟩

theorem orb_trans {i j k : Fin r} (h1 : orb D i j) (h2 : orb D j k) : orb D i k := by
  obtain ⟨g, hg⟩ := (orb_iff D i j).1 h1
  obtain ⟨g', hg'⟩ := (orb_iff D j k).1 h2
  exact (orb_iff D i k).2 ⟨G.mul g' g, by rw [D.perm_mul, hg, hg']⟩

theorem orb_perm (g : Fin G.m) (i : Fin r) : orb D i (D.perm g i) := (orb_iff D _ _).2 ⟨g, rfl⟩

theorem full_def (i : Fin r) :
    fullRelCoroot D i = linComb D.coroot (fun j => if orb D i j then 1 else 0) := by
  unfold fullRelCoroot orb
  congr 1

theorem full_fixed (i : Fin r) : IsGaloisFixed D (fullRelCoroot D i) := by
  intro g
  rw [full_def, act_linComb]
  congr 1
  funext j
  have : orb D i (D.perm (G.inv g) j) ↔ orb D i j := by
    constructor
    · intro h
      have h2 : orb D (D.perm (G.inv g) j) j := by
        have := orb_perm D g (D.perm (G.inv g) j)
        rwa [perm_perm_inv] at this
      exact orb_trans D h h2
    · intro h
      exact orb_trans D h (orb_perm D _ _)
  by_cases hh : orb D i j
  · rw [if_pos hh, if_pos (this.2 hh)]
  · rw [if_neg hh, if_neg (fun h => hh (this.1 h))]

theorem typeII_iff (i : Fin r) :
    isTypeII D i = true ↔ ∃ j, orb D i j ∧ j ≠ i ∧ dot (D.root i) (D.coroot j) = -1 := by
  unfold isTypeII orb
  rw [finAny_iff]
  simp [Bool.and_eq_true, and_assoc]

theorem dot_full (χ : Fin n → Int) (i : Fin r) :
    dot χ (fullRelCoroot D i) = ∑ j, (if orb D i j then 1 else 0) * dot χ (D.coroot j) := by
  rw [full_def, dot_linComb]

theorem pairing (i : Fin r) :
    ((isTypeII D i = false ∧ dot (D.root i) (fullRelCoroot D i) = 2) ∨
     (isTypeII D i = true ∧ dot (D.root i) (redRelCoroot D i) = 2 ∧
      ∃ j : Fin r, sameOrbitBool D.perm i j = true ∧ j ≠ i ∧
        dot (vecAdd (D.root i) (D.root j)) (fullRelCoroot D i) = 2)) := by
  rcases D.orbit_dichotomy i with h1 | ⟨j, hj, hji, hall, hd1, hd2⟩
  · left
    have hf : isTypeII D i = false := by
      rcases hII : isTypeII D i with _ | _
      · rfl
      · obtain ⟨j, hj, hji, hd⟩ := (typeII_iff D i).1 hII
        rw [h1 j hj hji] at hd
        exact absurd hd (by decide)
    refine ⟨hf, ?_⟩
    rw [dot_full, Finset.sum_eq_single i]
    · rw [if_pos (orb_refl D i), D.pairing_diag]; ring
    · intro b _ hb
      by_cases hob : orb D i b
      · rw [if_pos hob, h1 b hob hb]; ring
      · rw [if_neg hob]; ring
    · simp
  · right
    have hII : isTypeII D i = true := (typeII_iff D i).2 ⟨j, hj, hji, hd1⟩
    have hsum : ∀ χ : Fin n → Int, dot χ (fullRelCoroot D i) =
        dot χ (D.coroot i) + dot χ (D.coroot j) := by
      intro χ
      rw [dot_full, Fintype.sum_eq_add i j (Ne.symm hji)]
      · rw [if_pos (orb_refl D i), if_pos (show orb D i j from hj)]; ring
      · intro x ⟨hxi, hxj⟩
        by_cases hox : orb D i x
        · rcases hall x hox with h | h
          · exact absurd h hxi
          · exact absurd h hxj
        · rw [if_neg hox]; ring
    refine ⟨hII, ?_, j, hj, hji, ?_⟩
    · unfold redRelCoroot
      rw [if_pos hII, dot_scale_right, hsum, D.pairing_diag, hd1]; ring
    · rw [dot_add_left, hsum, hsum, D.pairing_diag, D.pairing_diag, hd1, hd2]; ring

theorem fixed_coef (c : Fin r → Int) (hfix : IsGaloisFixed D (linComb D.coroot c))
    (i j : Fin r) (h : orb D i j) : c i = c j := by
  obtain ⟨g, rfl⟩ := (orb_iff D i j).1 h
  have h1 := hfix g
  rw [act_linComb] at h1
  have h2 := congrFun (coef_unique D _ _ h1) (D.perm g i)
  rw [perm_inv_perm] at h2
  exact h2

noncomputable def rep (k : Fin r) : Fin r :=
  (Finset.univ.filter (fun j => orb D k j)).min' ⟨k, by simp [orb_refl]⟩

theorem rep_orb (k : Fin r) : orb D k (rep D k) := by
  have := Finset.min'_mem (Finset.univ.filter (fun j => orb D k j)) ⟨k, by simp [orb_refl]⟩
  exact (Finset.mem_filter.1 this).2

theorem rep_eq {k k' : Fin r} (h : orb D k k') : rep D k = rep D k' := by
  unfold rep
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h2 => orb_trans D (orb_symm D h) h2, fun h2 => orb_trans D h h2⟩

theorem linComb_full (c : Fin r → Int) :
    linComb (fullRelCoroot D) c =
      linComb D.coroot (fun k => ∑ j, c j * (if orb D j k then 1 else 0)) := by
  rw [linComb_eq, linComb_eq]
  simp only [full_def, linComb_eq, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]

theorem abs_to_full (α : Fin n → Int) (hfix : IsGaloisFixed D α) (c : Fin r → Int)
    (hc : α = linComb D.coroot c) :
    α = linComb (fullRelCoroot D) (fun j => if rep D j = j then c j else 0) := by
  rw [linComb_full, hc]
  congr 1
  funext k
  rw [Finset.sum_eq_single (rep D k)]
  · have h1 : rep D (rep D k) = rep D k := (rep_eq D (rep_orb D k)).symm
    rw [if_pos h1, if_pos (orb_symm D (rep_orb D k)), mul_one]
    subst hc
    exact fixed_coef D c hfix _ _ (rep_orb D k)
  · intro b _ hb
    by_cases h1 : rep D b = b
    · by_cases h2 : orb D b k
      · exact absurd (h1.symm.trans (rep_eq D h2)) hb
      · rw [if_neg h2]; ring
    · rw [if_neg h1]; ring
  · simp

theorem full_to_red (c : Fin r → Int) :
    vecScale 2 (linComb (fullRelCoroot D) c) =
      linComb (redRelCoroot D) (fun j => if isTypeII D j then c j else 2 * c j) := by
  have hv : ∀ x : Fin n → Int, vecScale 2 x = (2 : Int) • x := fun x => rfl
  rw [hv, linComb_eq, linComb_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold redRelCoroot
  split_ifs
  · rw [hv, smul_smul, smul_smul, mul_comm]
  · rw [smul_smul]

theorem full_in_abs (c : Fin r → Int) :
    InAbsCorootLattice D (linComb (fullRelCoroot D) c) := by
  rw [linComb_full]; exact ⟨_, rfl⟩

theorem red_in_abs (c : Fin r → Int) :
    InAbsCorootLattice D (linComb (redRelCoroot D) c) := by
  have : linComb (redRelCoroot D) c =
      linComb (fullRelCoroot D) (fun j => if isTypeII D j then 2 * c j else c j) := by
    rw [linComb_eq, linComb_eq]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold redRelCoroot
    split_ifs
    · rw [show vecScale 2 (fullRelCoroot D j) = (2 : Int) • fullRelCoroot D j from rfl,
        smul_smul, mul_comm]
    · rfl
  rw [this]; exact full_in_abs D _

theorem fixed_scale (α : Fin n → Int) (h : IsGaloisFixed D α) (d : Int) :
    IsGaloisFixed D (vecScale d α) := by
  intro g
  have : vecScale d α = d • α := rfl
  rw [this, act_smul, h g]

theorem scale_scale (a b : Int) (α : Fin n → Int) :
    vecScale a (vecScale b α) = vecScale (a * b) α := by
  funext t; simp [vecScale]; ring

theorem part1 :
      (∀ i : Fin r,
        IsGaloisFixed D (fullRelCoroot D i) ∧
        InAbsCorootLattice D (fullRelCoroot D i) ∧
        ((isTypeII D i = false ∧ dot (D.root i) (fullRelCoroot D i) = 2) ∨
         (isTypeII D i = true ∧ dot (D.root i) (redRelCoroot D i) = 2 ∧
          ∃ j : Fin r, sameOrbitBool D.perm i j = true ∧ j ≠ i ∧
            dot (vecAdd (D.root i) (D.root j)) (fullRelCoroot D i) = 2))) ∧
      (∀ α : Fin n → Int, IsGaloisFixed D α →
        (InAbsCorootLattice D α ↔ InFullRelCorootLattice D α) ∧
        (InAbsCorootLattice D α → InRedRelCorootLattice D (vecScale 2 α)) ∧
        ((∃ d : Nat, 0 < d ∧ InAbsCorootLattice D (vecScale (Int.ofNat d) α)) ↔
         (∃ d : Nat, 0 < d ∧ InRedRelCorootLattice D (vecScale (Int.ofNat d) α)))) := by
  have key : ∀ α : Fin n → Int, IsGaloisFixed D α → InAbsCorootLattice D α →
      InRedRelCorootLattice D (vecScale 2 α) := by
    rintro α hf ⟨c, hc⟩
    rw [abs_to_full D α hf c hc, full_to_red]
    exact ⟨_, rfl⟩
  refine ⟨fun i => ⟨full_fixed D i, ⟨_, full_def D i⟩, pairing D i⟩, fun α hf => ⟨?_, key α hf, ?_⟩⟩
  · constructor
    · rintro ⟨c, hc⟩
      exact ⟨_, abs_to_full D α hf c hc⟩
    · rintro ⟨c, hc⟩
      rw [hc]; exact full_in_abs D c
  · constructor
    · rintro ⟨d, hd, habs⟩
      refine ⟨2 * d, by omega, ?_⟩
      have := key _ (fixed_scale D α hf _) habs
      rw [scale_scale] at this
      have e : Int.ofNat (2 * d) = 2 * Int.ofNat d := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring
      rw [e]; exact this
    · rintro ⟨d, hd, ⟨c, hc⟩⟩
      refine ⟨d, hd, ?_⟩
      rw [hc]; exact red_in_abs D c

theorem perm_inv_of {g : Fin G.m} {y z : Fin r} (h : D.perm g y = z) : D.perm (G.inv g) z = y := by
  rw [← h, perm_inv_perm]

theorem cocycle (x : Fin n → Int) (a : Fin G.m → Fin r → Int)
    (ha : ∀ g, vecSub (D.act g x) x = linComb D.coroot (a g)) (g h : Fin G.m) (k : Fin r) :
    a (G.mul g h) k = a h (D.perm (G.inv g) k) + a g k := by
  have e : ∀ g, D.act g x = x + linComb D.coroot (a g) := by
    intro g
    have := ha g
    rw [← this]; funext t; simp [vecSub]
  have h1 : linComb D.coroot (a (G.mul g h)) =
      linComb D.coroot ((fun j => a h (D.perm (G.inv g) j)) + a g) := by
    rw [← linComb_add, ← act_linComb]
    have := e (G.mul g h)
    rw [D.act_mul, e h] at this
    have h2 : D.act g (x + linComb D.coroot (a h)) = D.act g x + D.act g (linComb D.coroot (a h)) :=
      D.act_add g _ _
    rw [h2, e g] at this
    have h3 := congrArg (fun y => y - x) this
    rw [show x + linComb D.coroot (a g) + D.act g (linComb D.coroot (a h)) - x
        = D.act g (linComb D.coroot (a h)) + linComb D.coroot (a g) by abel] at h3
    rw [h3]; abel
  have := congrFun (coef_unique D _ _ h1) k
  simpa using this

theorem stab_zero (x : Fin n → Int) (a : Fin G.m → Fin r → Int)
    (ha : ∀ g, vecSub (D.act g x) x = linComb D.coroot (a g)) (h : Fin G.m) (o : Fin r)
    (ho : D.perm h o = o) : a h o = 0 := by
  have ho' : D.perm (G.inv h) o = o := by
    conv_lhs => rw [← ho]
    rw [perm_inv_perm]
  have hs : ∑ h', a (G.mul h h') o = ∑ h', a h' o :=
    Equiv.sum_comp (leftMul G h) (fun h' => a h' o)
  simp only [cocycle D x a ha, ho', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at hs
  have hm := G.hm
  have : (G.m : Int) * a h o = 0 := by
    rw [← nsmul_eq_mul]; linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · omega
  · exact h0

theorem h1_vanish (x : Fin n → Int)
    (hx : ∀ g : Fin G.m, InAbsCorootLattice D (vecSub (D.act g x) x)) :
    ∃ x' : Fin n → Int, IsGaloisFixed D x' ∧ InAbsCorootLattice D (vecSub x x') := by
  choose a ha using hx
  have ha' : ∀ g, vecSub (D.act g x) x = linComb D.coroot (a g) := ha
  have hex : ∀ k, ∃ g, D.perm g (rep D k) = k := fun k =>
    (orb_iff D _ _).1 (orb_symm D (rep_orb D k))
  choose s hs using hex
  let q : Fin r → Int := fun k => - a (s k) k
  have claim : ∀ g k, a g k = q (D.perm (G.inv g) k) - q k := by
    intro g k
    set k' := D.perm (G.inv g) k with hk'
    have hrep : rep D k' = rep D k := (rep_eq D (orb_perm D (G.inv g) k)).symm
    set o := rep D k with ho
    have hs1 : D.perm (s k) o = k := hs k
    have hs2 : D.perm (s k') o = k' := by rw [← hrep]; exact hs k'
    let h := G.mul (G.inv (s k)) (G.mul g (s k'))
    have hh : D.perm h o = o := by
      show D.perm (G.mul (G.inv (s k)) (G.mul g (s k'))) o = o
      rw [D.perm_mul, D.perm_mul, hs2, hk', perm_perm_inv]
      exact perm_inv_of D hs1
    have hsh : G.mul (s k) h = G.mul g (s k') := by
      show G.mul (s k) (G.mul (G.inv (s k)) (G.mul g (s k'))) = _
      rw [← G.mul_assoc, mul_inv', G.one_mul]
    have c1 := cocycle D x a ha' (s k) h k
    have c2 := cocycle D x a ha' g (s k') k
    rw [hsh, c2] at c1
    have hinv : D.perm (G.inv (s k)) k = o := perm_inv_of D hs1
    rw [hinv, stab_zero D x a ha' h o hh] at c1
    show a g k = - a (s k') k' - - a (s k) k
    linarith
  refine ⟨x - linComb D.coroot q, ?_, ⟨q, ?_⟩⟩
  · intro g
    rw [act_sub, act_linComb]
    have e : D.act g x = x + linComb D.coroot (a g) := by
      rw [← ha' g]; funext t; simp [vecSub]
    rw [e]
    have : a g = (fun j => q (D.perm (G.inv g) j)) - q := by
      funext k; rw [claim]; rfl
    rw [this, ← linComb_sub]
    abel
  · funext t; simp [vecSub]

theorem part2 :
      (∀ x : Fin n → Int,
        (∀ g : Fin G.m, InAbsCorootLattice D (vecSub (D.act g x) x)) →
        ∃ x' : Fin n → Int,
          IsGaloisFixed D x' ∧ InAbsCorootLattice D (vecSub x x')) ∧
      (∀ x1 x2 : Fin n → Int, IsGaloisFixed D x1 → IsGaloisFixed D x2 →
        (InAbsCorootLattice D (vecSub x1 x2) ↔ InFullRelCorootLattice D (vecSub x1 x2))) := by
  refine ⟨h1_vanish D, fun x1 x2 h1 h2 => ?_⟩
  have hf : IsGaloisFixed D (vecSub x1 x2) := by
    intro g
    show D.act g (x1 - x2) = x1 - x2
    rw [act_sub, h1 g, h2 g]
  exact ((part1 D).2 _ hf).1

theorem part3
    (hC : ∀ c : Fin r → Int,
        (∀ i : Fin r, finSumInt (fun j => dot (D.root i) (D.coroot j) * c j) = 0) →
        ∀ j : Fin r, c j = 0)
    (α : Fin n → Int) (horth : ∀ i : Fin r, dot (D.root i) α = 0)
    (hα : InAbsCorootLattice D α) : α = zeroVec n := by
  obtain ⟨c, rfl⟩ := hα
  have hc : ∀ j, c j = 0 := by
    apply hC
    intro i
    have := horth i
    rw [dot_linComb] at this
    rw [finSumInt_eq, ← this]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have : c = 0 := funext hc
  subst this
  rw [linComb_eq]
  funext t
  simp [zeroVec]

end

end OMA.S271970

namespace OMA.S271970

def su3D : QuasiSplitRootDatum z2Group 3 2 where
  root := su3Simple
  coroot := su3Simple
  act := su3Act
  perm := su3Perm
  pairing_diag := by decide
  coroot_indep := by
    intro c hc i
    have h0 := congrFun hc ⟨0, by decide⟩
    have h2 := congrFun hc ⟨2, by decide⟩
    simp [linComb, finSumInt, su3Simple, zeroVec] at h0 h2
    fin_cases i
    · simpa using h0
    · simpa using h2
  act_add := by
    intro g u v
    funext t
    rcases g with ⟨_ | _ | _, hg⟩
    · rfl
    · fin_cases t <;> simp [su3Act, vecAdd] <;> ring
    · exfalso; change _ < 2 at hg; omega
  act_one := by intro v; rfl
  act_mul := by
    intro g h v
    funext t
    rcases g with ⟨_ | _ | _, hg⟩ <;> rcases h with ⟨_ | _ | _, hh⟩
    all_goals first
      | (exfalso; change _ < 2 at hg; omega)
      | (exfalso; change _ < 2 at hh; omega)
      | (fin_cases t <;> simp [su3Act, z2Group])
  perm_one := by decide
  perm_mul := by decide
  act_coroot := by
    intro g i
    funext t
    revert g i t
    decide
  orbit_dichotomy := by
    intro i
    right
    refine ⟨⟨(i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
    revert i
    decide

end OMA.S271970

namespace OMA.S271970

theorem part4 : ∃ D : QuasiSplitRootDatum z2Group 3 2,
      (∀ i, D.root i = su3Simple i) ∧ (∀ i, D.coroot i = su3Simple i) ∧
      (∀ g v, D.act g v = su3Act g v) ∧ (∀ g i, D.perm g i = su3Perm g i) ∧
      IsGaloisFixed D su3Eta ∧
      InAbsCorootLattice D su3Eta ∧
      InFullRelCorootLattice D su3Eta ∧
      ¬ InRedRelCorootLattice D su3Eta ∧
      InRedRelCorootLattice D (vecScale 2 su3Eta) := by
  have hfix : IsGaloisFixed su3D su3Eta := by
    intro g
    funext t
    revert g t
    decide
  have habs : InAbsCorootLattice su3D su3Eta := ⟨fun _ => 1, by funext t; revert t; decide⟩
  have hP := (part1 su3D).2 su3Eta hfix
  refine ⟨su3D, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hfix, habs,
    hP.1.1 habs, ?_, hP.2.1 habs⟩
  rintro ⟨c, hc⟩
  have hII : ∀ j, isTypeII su3D j = true := by decide
  have h := congrFun hc ⟨0, by decide⟩
  simp only [linComb, finSumInt_eq, redRelCoroot, hII, if_true, vecScale] at h
  have e1 : su3Eta ⟨0, by decide⟩ = 1 := rfl
  rw [e1] at h
  have : ∑ j : Fin 2, c j * (2 * fullRelCoroot su3D j ⟨0, by decide⟩) =
      2 * ∑ j : Fin 2, c j * fullRelCoroot su3D j ⟨0, by decide⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [this] at h
  omega

end OMA.S271970

theorem OMA.solution : type_of% @OMA.S_mo_271970.main :=
  ⟨fun _ _ _ D => OMA.S271970.part1 D, fun _ _ _ D => OMA.S271970.part2 D,
    fun _ _ _ D hC α horth hα => OMA.S271970.part3 D hC α horth hα, OMA.S271970.part4⟩
