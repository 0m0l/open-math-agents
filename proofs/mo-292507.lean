import OMAStatements.S_mo_292507
import Mathlib

/- Positive residues as a membership test for Dao semigroups.
The generator recurrence and the gcd argument adapt caa1982's Lean proof.
See also jvvk's MathOverflow answer https://mathoverflow.net/a/516265
and Jandhyala, The Frobenius Number of Dao's Cyclic Semigroups. -/
open Finset OMA.S_mo_292507
namespace OMA.Dao
open scoped Fin.NatCast

variable {D n : ℕ}

def R (x : ZMod D) := D - (-x).val

theorem pos [NeZero D] (x : ZMod D) : 0 < R x :=
  Nat.sub_pos_of_lt (ZMod.val_lt _)

theorem rep [NeZero D] (x : ZMod D) : (R x : ZMod D) = x := by
  simp [R, Nat.cast_sub (ZMod.val_lt (-x)).le]

theorem least [NeZero D] {x : ZMod D} {y : ℕ} (hy : 0 < y)
    (h : (y : ZMod D) = x) : R x ≤ y := by
  by_contra! hlt
  rw [← rep x, ZMod.natCast_eq_natCast_iff] at h
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((Nat.modEq_iff_dvd' hlt.le).mp h)
  unfold R at *
  omega

def H (u : Fin n → ZMod D) (x : ZMod D) := ∑ i, R (x * u i)

theorem castH [NeZero D] {u : Fin n → ZMod D} (hu : ∑ i, u i = 1) (x : ZMod D) :
    (H u x : ZMod D) = x := by simp [H, rep, ← mul_sum, hu]

theorem memB {m : ℕ} {a : ℕ → ℕ} :
    m ∈ S n a ↔ m ∈ AddSubmonoid.closure (Set.range (fun i : Fin n => gen n a i)) := by
  simp only [AddSubmonoid.mem_closure_range_iff_of_fintype, smul_eq_mul]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun i => c i, Finset.sum_range _⟩
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => if h : i < n then c ⟨i,h⟩ else 0, ?_⟩
    rw [Finset.sum_range]
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-292507.lean#L8-L13 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-292507.lean#L15-L36 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-292507.lean#L115-L138 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-292507.lean#L278-L378 (via LTS Wiki)
theorem criterion (a : ℕ → ℕ) (hn : 2 ≤ n) (ha : ∀ i < n, 0 < a i)
    (hg : (range n).gcd (gen n a) = 1) (hD : ∏ i ∈ range n, a i = D + 1) :
    0 < D ∧ MinGen n a ∧ ∃ u : Fin n → ZMod D, (∀ i : Fin n, gen n a i * u i = (1 : ZMod D)) ∧
      (∑ i, u i = 1) ∧ ∀ m : ℕ, 0 < m → (m ∈ S n a ↔ H u m ≤ m) := by
  have : NeZero n := ⟨by omega⟩
  let A (i : Fin n) := a i
  let g (i : Fin n) := gen n a i
  let P (i : Fin n) (k : ℕ) := ∏ t ∈ range k, A (i + (t : Fin n))
  have sp (i) : ∑ j ∈ range n, P i j = g i := by
    simp [P, A, g, gen, Fin.val_add, Fin.val_natCast]
  have p (i) : P i n = D + 1 := by
      rw [← hD, Finset.prod_range a]
      simpa [P, Finset.prod_range] using Equiv.prod_comp (Equiv.addLeft i) A
  have K (i) : A i * g (i+1) = g i + D := by
    have t (j) : P i (j+1) = A i * P (i+1) j := by
      simp [P, prod_range_succ', add_left_comm, add_comm, mul_comm]
    have e := sum_range_succ' (P i) n
    rw [sum_range_succ (P i) n, sp i, p] at e
    rw [show P i 0 = 1 by simp [P]] at e
    simp only [t, ← mul_sum, sp] at e
    omega
  have full (i : Fin n) (k : ℕ) : g (i + (k : Fin n)) * P i k =
      g i + D * ∑ t ∈ range k, P i t := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      rw [sum_range_succ, Nat.cast_succ, ← add_assoc,
        show P i (k+1) = P i k * A (i+k) by simp [P, prod_range_succ],
        mul_left_comm, mul_comm _ (A _), K, mul_add, mul_comm _ (g _), ih]
      ring
  have step (i : Fin n) (k : ℕ) : (g (i + (k : Fin n)) : ZMod D) * P i k = g i := by
    rw [← Nat.cast_mul, full]
    simp
  let u (i) := (g i : ZMod D)⁻¹
  have cop (j) : Nat.Coprime (g j) D := by
    rw [Nat.Coprime, ← Nat.dvd_one, ← hg]
    apply Finset.dvd_gcd
    intro k hk
    let i : Fin n := ⟨k, mem_range.mp hk⟩
    have e := step i (j-i).val
    rw [Fin.cast_val_eq_self, add_sub_cancel, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] at e
    exact (e.dvd_iff (Nat.gcd_dvd_right _ _)).mp ((Nat.gcd_dvd_left _ _).mul_right _)
  have inv (j) : (g j : ZMod D) * u j = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr (cop j))
  have d : 0 < D := by
    by_contra! h
    have h1 (t) (ht : t < n) : a t = 1 :=
      Nat.dvd_one.mp (by simpa [hD, Nat.eq_zero_of_le_zero h] using dvd_prod_of_mem a (mem_range.mpr ht))
    have : n ∣ (range n).gcd (gen n a) := by
      apply Finset.dvd_gcd
      intro i _
      unfold gen
      rw [sum_congr rfl fun j _ => prod_eq_one fun t _ => h1 _ (Nat.mod_lt _ (by omega))]
      simp
    rw [hg, Nat.dvd_one] at this
    omega
  have : NeZero D := ⟨d.ne'⟩
  have prop (i j : Fin n) : (P i j : ZMod D) = g i * u (i+j) := by
    have e := step i j
    rw [Fin.cast_val_eq_self] at e
    rw [← e, mul_comm _ (P i j : ZMod D), mul_assoc, inv, mul_one]
  have usum : ∑ i, u i = 1 := by
    have e := congrArg (Nat.cast : ℕ → ZMod D) (sp 0)
    rw [Finset.sum_range, Nat.cast_sum] at e
    simp only [prop, zero_add, ← mul_sum] at e
    have eq := congrArg (fun x => x * u 0) e
    change ((g 0 : ZMod D) * ∑ i, u i) * u 0 = (g 0 : ZMod D) * u 0 at eq
    rwa [mul_right_comm, inv, one_mul] at eq
  let B := AddSubmonoid.closure (Set.range g)
  have genB (i) (k : ℕ) : k * g i ∈ B := by
    simpa using B.nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) k
  have forward (x : ℕ) (hx : x ∈ B) : 0 < x → H u x ≤ x ∧ x + D ∈ B := by
    induction hx using AddSubmonoid.closure_induction with
    | zero => simp
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro _
      refine ⟨?_, (K i) ▸ genB (i+1) (A i)⟩
      unfold H
      conv_rhs => rw [← sp, Finset.sum_range]
      rw [← Equiv.sum_comp (Equiv.addLeft i)]
      exact sum_le_sum fun j _ =>
        least (prod_pos fun t _ => ha _ (Fin.isLt _)) (prop i j)
    | add x y hx hy ihx ihy =>
      rcases eq_or_ne x 0 with rfl|hx'
      · simpa using ihy
      rcases eq_or_ne y 0 with rfl|hy'
      · simpa using ihx
      obtain ⟨lx, px⟩ := ihx (by omega)
      intro _
      refine ⟨le_trans ?_ (add_le_add lx (ihy (by omega)).1), ?_⟩
      · unfold H
        rw [← sum_add_distrib]
        exact sum_le_sum fun i _ => least (add_pos (pos _) (pos _)) (by simp [rep, add_mul])
      · rw [add_right_comm]
        exact B.add_mem px hy
  have pp (i k) : 0 < P i k := prod_pos fun t _ => ha _ (Fin.isLt _)
  have gp (i) : 0 < g i := by
    rw [← sp]
    exact sum_pos (fun _ _ => pp _ _) (by simp; omega)
  have inj : Function.Injective g := by
    intro i j hij
    by_contra ne
    let k := (j-i).val
    have kp : 0 < k := Nat.pos_of_ne_zero fun h => ne (sub_eq_zero.mp (Fin.ext h)).symm
    have l : StrictMono fun t => ∑ r ∈ range t, P i r := by
      apply strictMono_nat_of_lt_succ
      intro t
      rw [sum_range_succ]
      exact Nat.lt_add_of_pos_right (pp i t)
    have s := l (show k < n from (j-i).isLt)
    dsimp at s
    rw [sp] at s
    have h := full i k
    rw [show i + (k : Fin n) = j by simp [k], ← hij] at h
    have v : g i ∣ D * ∑ t ∈ range k, P i t := by
      rw [← Nat.dvd_add_right (dvd_refl (g i)), ← h]
      exact dvd_mul_right _ _
    have hco := cop i
    exact (not_le_of_gt s) (Nat.le_of_dvd (sum_pos (fun _ _ => pp _ _) (by simpa using kp.ne'))
      (hco.dvd_of_dvd_mul_left v))
  have minimal : MinGen n a := by
    rintro i hi ⟨c,h⟩
    let I : Fin n := ⟨i,hi⟩
    let T := (range n).erase i
    have hpos : 0 < ∑ j ∈ T, c j * gen n a j := h ▸ gp I
    obtain ⟨j,hj,cp⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
    obtain ⟨ne,hj'⟩ := mem_erase.mp hj
    let J : Fin n := ⟨j,mem_range.mp hj'⟩
    let y := (c j - 1) * g J + ∑ r ∈ T.erase j, c r * gen n a r
    have eq : g I = g J + y := by
      have h1 : 0 < c j := Nat.pos_of_ne_zero (left_ne_zero_of_mul cp)
      rw [← add_sum_erase T _ hj] at h
      unfold y
      rw [← add_assoc, add_comm (g J), ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      exact h
    have yp : 0 < y := Nat.pos_of_ne_zero fun yz =>
      ne (congrArg Fin.val (inj (by simpa [yz] using eq)).symm)
    have yb : y ∈ B := B.add_mem (genB _ _) (B.sum_mem fun r hr =>
      genB ⟨r, mem_range.mp (mem_of_mem_erase (mem_of_mem_erase hr))⟩ _)
    have ll := add_le_add (forward _ (AddSubmonoid.subset_closure
      (Set.mem_range_self J)) (gp J)).1 (forward _ yb yp).1
    rw [← eq] at ll
    apply (not_lt_of_ge ll)
    unfold H
    conv_lhs => rw [← sp, Finset.sum_range]
    rw [← sum_add_distrib, ← Equiv.sum_comp (Equiv.addLeft I)
      (fun t => R ((g J : ZMod D) * u t) + R ((y : ZMod D) * u t))]
    apply sum_lt_sum
    · intro t _
      have b : P I t ≤ D+1 := by
        rw [← p I]
        exact Nat.le_of_dvd (pp _ _) (prod_dvd_prod_of_subset (range t) (range n) _ (range_mono t.isLt.le))
      have e := prop I t
      rw [eq, Nat.cast_add, add_mul, ← rep ((g J : ZMod D) * u (I+t)),
        ← rep ((y : ZMod D) * u (I+t)), ← Nat.cast_add, ZMod.natCast_eq_natCast_iff] at e
      change P I t ≤ R ((g J : ZMod D)*u (I+t)) + R ((y : ZMod D)*u (I+t))
      by_contra! z
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt z) ((Nat.modEq_iff_dvd' z.le).mp e.symm)
      have := pos ((g J : ZMod D)*u (I+t))
      have := pos ((y : ZMod D)*u (I+t))
      omega
    · refine ⟨0, mem_univ _, ?_⟩
      simp [P]
      have := pos ((g J : ZMod D)*u I)
      have := pos ((y : ZMod D)*u I)
      omega
  refine ⟨d, minimal, u, inv, usum, ?_⟩
  intro m hm
  rw [memB]
  refine ⟨fun h => (forward m h hm).1, fun h => ?_⟩
  let r (i) := R ((m : ZMod D) * u i)
  have rp (i) : 0 < r i := pos _
  have digits (i) : ∃ k : ℕ, A i * r i = r (i+1) + D * k := by
    have t := prop i 1
    have one : (1 : Fin n).val = 1 := by
      rw [← Nat.cast_one, Fin.val_natCast, Nat.mod_eq_of_lt hn]
    rw [one] at t
    have c : ((A i * r i : ℕ) : ZMod D) = (m : ZMod D) * u (i+1) := by
      have q : (A i : ZMod D) = g i * u (i+1) := by simpa [P] using t
      simp only [r, Nat.cast_mul, rep, q]
      calc
        _ = ((g i : ZMod D) * u i) * ((m : ZMod D) * u (i+1)) := by ring
        _ = _ := by rw [inv, one_mul]
    have l : r (i+1) ≤ A i * r i := least (Nat.mul_pos (ha _ i.isLt) (rp i)) c
    rw [← rep ((m : ZMod D) * u (i+1)), ZMod.natCast_eq_natCast_iff] at c
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' l).mp c.symm
    exact ⟨k, by omega⟩
  choose b hb using digits
  have base : H u m ∈ B := by
    have t (i) : D * (b i * g (i+1)) + r (i+1) * g (i+1) = D * r i + r i * g i := by
      calc
        _ = (r (i+1) + D * b i) * g (i+1) := by ring
        _ = _ := by rw [← hb, mul_right_comm, K]; ring
    have e := sum_congr (s₁ := univ) rfl (fun i _ => t i)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← Equiv.sum_comp (Equiv.addRight 1) (fun i => r i * g i)] at e
    have E : ∑ i, b i * g (i+1) = H u m :=
      Nat.eq_of_mul_eq_mul_left d (Nat.add_right_cancel e)
    rw [← E]
    exact B.sum_mem fun i _ => genB _ _
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp (castH usum m))
  have rise (j : ℕ) : H u m + D * j ∈ B := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [Nat.mul_succ, ← add_assoc]
      refine (forward _ ih ?_).2
      exact Nat.add_pos_left (sum_pos (fun i _ => pos _) univ_nonempty) _
  rw [show m = H u m + D * k by omega]
  exact rise _

/-- All the pseudo-Frobenius numbers, and even the complementary elements
of the other gaps. Minimal generation is unnecessary. -/
theorem gaps (a : ℕ → ℕ) (hn : 2 ≤ n) (ha : ∀ i < n, 0 < a i)
    (hg : (range n).gcd (gen n a) = 1) (hD : ∏ i ∈ range n, a i = D+1) :
    IsGreatest {m : ℕ | m ∉ S n a} ((n-1)*D) ∧
    (∀ x : ℕ, (x ∉ S n a ∧ ∀ y ∈ S n a, 0 < y → x+y ∈ S n a) ↔
      0 < x ∧ x ≤ (n-1)*D ∧ D ∣ x) ∧
    ∀ x : ℕ, x ∉ S n a → ¬D ∣ x → (n-1)*D-x ∈ S n a := by
  obtain ⟨d,_,u,inv,hu,h⟩ := criterion a hn ha hg hD
  have : NeZero D := ⟨d.ne'⟩
  let F := (n-1)*D
  have e : F + D = n*D := by
    unfold F
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have pf : 0 < F := Nat.mul_pos (by omega) d
  have gap (x : ℕ) (hx : x ∉ S n a) : 0 < x ∧ x+D ≤ H u x ∧ x ≤ F := by
    have p : 0 < x := Nat.pos_of_ne_zero fun hx0 =>
      hx ⟨fun _ => 0, by simp [hx0]⟩
    rw [h x p, not_le] at hx
    have b : H u x ≤ n*D := by
      simpa [H] using sum_le_sum (s := univ) fun i _ =>
        show R ((x : ZMod D) * u i) ≤ D from Nat.sub_le _ _
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hx)
      ((Nat.modEq_iff_dvd' hx.le).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp (castH hu x)).symm)
    omega
  have mult (x) (xp : 0 < x) (xf : x ≤ F) (xd : D ∣ x) : x ∉ S n a := by
    rw [h x xp]
    simp [H, (ZMod.natCast_eq_zero_iff x D).mpr xd, R]
    omega
  have df : D ∣ F := dvd_mul_left _ _
  have top := mult F pf le_rfl df
  have refl (x) (hx : x ∉ S n a) (hd : ¬D ∣ x) : F-x ∈ S n a := by
    obtain ⟨_,l,b⟩ := gap x hx
    rw [h (F-x) (Nat.sub_pos_of_lt (lt_of_le_of_ne b (by rintro rfl; contradiction)))]
    rw [Nat.cast_sub b, (ZMod.natCast_eq_zero_iff F D).mpr df, zero_sub]
    have t (i) : R ((x : ZMod D)*u i) + R (-((x : ZMod D)*u i)) = D := by
      have : NeZero ((x : ZMod D)*u i) := by
        constructor
        intro z
        apply hd
        rw [← ZMod.natCast_eq_zero_iff, ← mul_one (x : ZMod D), ← inv i, mul_left_comm, z, mul_zero]
      rw [R, R, neg_neg, ZMod.val_neg_of_ne_zero]
      have := ZMod.val_lt ((x : ZMod D)*u i)
      omega
    have r : H u x + H u (-x) = n*D := by
      simp [H, ← sum_add_distrib, t]
    omega
  refine ⟨⟨top, fun x hx => (gap x hx).2.2⟩, ?_, refl⟩
  intro x
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨xp,_,b⟩ := gap x hx
    refine ⟨xp,b,?_⟩
    by_contra hd
    have hh := hy (F-x) (refl x hx hd) (Nat.sub_pos_of_lt (lt_of_le_of_ne b (by rintro rfl; contradiction)))
    exact top (Nat.add_sub_of_le b ▸ hh)
  · rintro ⟨p,b,dx⟩
    refine ⟨mult x p b dx, fun y hy py => ?_⟩
    rw [h y py] at hy
    rw [h _ (by omega), Nat.cast_add, (ZMod.natCast_eq_zero_iff x D).mpr dx, zero_add]
    omega

end OMA.Dao

theorem OMA.solution : type_of% @OMA.S_mo_292507.main := by
  intro n a hn ha hg _
  exact (OMA.Dao.gaps a hn ha hg (Nat.succ_pred_eq_of_pos
    (prod_pos fun i hi => ha _ (mem_range.mp hi))).symm).1
