import OMAStatements.S_mo_410220
import Mathlib

-- Credit: @pankajarm

namespace OMA.X410220

theorem foldl_add_eq {M : Type} [AddCommMonoid M] (g : ℕ → M) (l : List ℕ) (z : M) :
    l.foldl (fun acc k => acc + g k) z = z + (l.map g).sum := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih => simp [ih, add_assoc]

theorem foldl_range_eq {M : Type} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    (List.range n).foldl (fun acc k => acc + g k) 0 = ∑ k ∈ Finset.range n, g k := by
  rw [foldl_add_eq, zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

def sR {R : Type} (z : R) (a : R → R → R) (N : Nat) (h : Int → R) : R :=
  (List.range (2 * N + 1)).foldl (fun acc (k : Nat) => a acc (h (Int.ofNat k - Int.ofNat N))) z

theorem supp_fin {M : Type} [Zero M] (h : ℤ → M) (N : ℕ)
    (hh : ∀ m : ℤ, N < m.natAbs → h m = 0) : (Function.support h).Finite := by
  apply (Set.finite_Icc (-(N:ℤ)) N).subset
  intro m hm
  simp only [Function.mem_support] at hm
  simp only [Set.mem_Icc]
  by_contra hc
  exact hm (hh m (by omega))

theorem sR_eq {M : Type} [AddCommMonoid M] (N : ℕ) (h : ℤ → M)
    (hh : ∀ m : ℤ, N < m.natAbs → h m = 0) :
    sR 0 (· + ·) N h = ∑ᶠ m, h m := by
  unfold sR
  rw [foldl_range_eq (fun k => h (Int.ofNat k - Int.ofNat N))]
  rw [finsum_eq_sum_of_support_subset h (s := Finset.Icc (-(N:ℤ)) N) ?_]
  · apply Finset.sum_nbij' (fun (k : ℕ) => (k:ℤ) - N) (fun (m : ℤ) => (m + N).toNat)
    · intro a ha; simp at ha ⊢ <;> omega
    · intro a ha; simp at ha ⊢ <;> omega
    · intro a ha; simp at ha ⊢ <;> omega
    · intro a ha; simp at ha ⊢ <;> omega
    · intro a ha; simp
  · intro m hm
    simp only [Function.mem_support] at hm
    simp only [Finset.coe_Icc, Set.mem_Icc]
    by_contra hc
    exact hm (hh m (by omega))

theorem fs_parity {M : Type} [AddCommMonoid M] (F : ℤ → M) (hF : (Function.support F).Finite) :
    ∑ᶠ m, F m = ∑ᶠ j, F (2 * j) + ∑ᶠ j, F (2 * j + 1) := by
  have h1 : Set.range (fun j : ℤ => 2 * j) ∪ Set.range (fun j : ℤ => 2 * j + 1) = Set.univ := by
    ext m; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    rcases Int.even_or_odd' m with ⟨k, hk | hk⟩
    · exact Or.inl ⟨k, hk.symm⟩
    · exact Or.inr ⟨k, hk.symm⟩
  have hd : Disjoint (Set.range (fun j : ℤ => 2 * j)) (Set.range (fun j : ℤ => 2 * j + 1)) := by
    rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; simp only at hb; omega
  rw [← finsum_mem_univ, ← h1, finsum_mem_union' hd (hF.subset Set.inter_subset_right)
    (hF.subset Set.inter_subset_right),
    finsum_mem_range (fun (a b : ℤ) (h : 2 * a = 2 * b) => by omega),
    finsum_mem_range (fun (a b : ℤ) (h : 2 * a + 1 = 2 * b + 1) => by omega)]

theorem fs_parity' {M : Type} [AddCommMonoid M] (F : ℤ → M) (hF : (Function.support F).Finite) :
    ∑ᶠ m, F m = ∑ᶠ j, F (2 * j) + ∑ᶠ j, F (2 * j - 1) := by
  rw [fs_parity F hF, ← finsum_comp_equiv (Equiv.addRight (1:ℤ)) (f := fun j => F (2 * j - 1))]
  congr 1; apply finsum_congr; intro j; simp only [Equiv.coe_addRight]; congr 1; ring

theorem fst_fs {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (F : ℤ → M × N)
    (hF : (Function.support F).Finite) : (∑ᶠ m, F m).1 = ∑ᶠ m, (F m).1 :=
  map_finsum (AddMonoidHom.fst M N) hF

theorem snd_fs {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (F : ℤ → M × N)
    (hF : (Function.support F).Finite) : (∑ᶠ m, F m).2 = ∑ᶠ m, (F m).2 :=
  map_finsum (AddMonoidHom.snd M N) hF

def IMul {A : Type} [NonUnitalNonAssocSemiring A] (act : ℤ → A → A) (f g h : ℤ → A) : Prop :=
  ∃ N : ℕ, (∀ n : ℤ, N < n.natAbs → f n = 0) ∧
    ∀ k : ℤ, h k = sR 0 (· + ·) N (fun m => f m * act m (g (k - m)))

theorem IMul_iff {A : Type} [NonUnitalNonAssocSemiring A] (act : ℤ → A → A) (f g h : ℤ → A) :
    IMul act f g h ↔ (∃ N : ℕ, ∀ n : ℤ, N < n.natAbs → f n = 0) ∧
      ∀ k, h k = ∑ᶠ m, f m * act m (g (k - m)) := by
  constructor
  · rintro ⟨N, hN, hk⟩
    refine ⟨⟨N, hN⟩, fun k => ?_⟩
    rw [hk k, sR_eq]
    intro m hm; rw [hN m hm, zero_mul]
  · rintro ⟨⟨N, hN⟩, hk⟩
    refine ⟨N, hN, fun k => ?_⟩
    rw [hk k, sR_eq]
    intro m hm; rw [hN m hm, zero_mul]

theorem fin_of_bdd {A : Type} [NonUnitalNonAssocSemiring A] (f : ℤ → A) (G : ℤ → A)
    (hf : ∃ N : ℕ, ∀ n : ℤ, N < n.natAbs → f n = 0) :
    (Function.support fun m => f m * G m).Finite := by
  obtain ⟨N, hN⟩ := hf
  exact supp_fin _ N (fun m hm => by rw [hN m hm, zero_mul])

section KW
variable {K : Type} [NonAssocCommRing K]

def stA (st : K → K) (x : K × K) : K × K := (st x.1, st x.2)

def sCP (st : K → K) (act : ℤ → K × K → K × K) (f : ℤ → K × K) : ℤ → K × K :=
  fun k => act k (stA st (f (-k)))

structure ActOK (st : K → K) (act : ℤ → K × K → K × K) : Prop where
  add : ∀ m x y, act m (x + y) = act m x + act m y
  mul : ∀ m x y, act m (x * y) = act m x * act m y
  comp : ∀ m n x, act m (act n x) = act (m + n) x
  zero' : ∀ x, act 0 x = x
  star : ∀ m x, act m (stA st x) = stA st (act m x)

theorem act_zero {st : K → K} {act : ℤ → K × K → K × K} (hA : ActOK st act) (m : ℤ) :
    act m 0 = 0 := by
  have := hA.add m 0 0
  rw [add_zero] at this
  simpa using this

theorem st_zero (st : K → K) (hsa : ∀ a b, st (a + b) = st a + st b) : st 0 = 0 := by
  have := hsa 0 0
  rw [add_zero] at this
  simpa using this

theorem stA_add (st : K → K) (hsa : ∀ a b, st (a + b) = st a + st b) (x y : K × K) :
    stA st (x + y) = stA st x + stA st y := by
  simp only [stA, Prod.fst_add, Prod.snd_add, hsa, Prod.mk_add_mk]

theorem stA_mul (st : K → K) (hsm : ∀ a b, st (a * b) = st a * st b) (x y : K × K) :
    stA st (x * y) = stA st x * stA st y := by
  simp only [stA, Prod.fst_mul, Prod.snd_mul, hsm, Prod.mk_mul_mk]

theorem stA_zero (st : K → K) (hsa : ∀ a b, st (a + b) = st a + st b) :
    stA st (0 : K × K) = 0 := by
  simp only [stA, Prod.fst_zero, Prod.snd_zero, st_zero st hsa, Prod.mk_zero_zero]

theorem stA_stA (st : K → K) (hss : ∀ a, st (st a) = a) (x : K × K) : stA st (stA st x) = x := by
  simp only [stA, hss]

def aH {st : K → K} {act : ℤ → K × K → K × K} (hA : ActOK st act)
    (hsa : ∀ a b, st (a + b) = st a + st b) (k : ℤ) : K × K →+ K × K where
  toFun x := act k (stA st x)
  map_zero' := by simp only [stA_zero st hsa, act_zero hA]
  map_add' x y := by simp only [stA_add st hsa, hA.add]

theorem a_inv {st : K → K} {act : ℤ → K × K → K × K} (hA : ActOK st act)
    (hss : ∀ a, st (st a) = a) (f : ℤ → K × K) : sCP st act (sCP st act f) = f := by
  funext k
  simp only [sCP, neg_neg]
  rw [← hA.star, stA_stA st hss, hA.comp, add_neg_cancel, hA.zero']

theorem a_add {st : K → K} {act : ℤ → K × K → K × K} (hA : ActOK st act)
    (hsa : ∀ a b, st (a + b) = st a + st b) (f g : ℤ → K × K) :
    sCP st act (fun n => f n + g n) = fun n => sCP st act f n + sCP st act g n := by
  funext k
  simp only [sCP, stA_add st hsa, hA.add]

theorem a_mul {st : K → K} {act : ℤ → K × K → K × K} (hA : ActOK st act)
    (hsa : ∀ a b, st (a + b) = st a + st b) (hsm : ∀ a b, st (a * b) = st a * st b)
    (f g h : ℤ → K × K) (hg : ∃ N : ℕ, ∀ n : ℤ, N < n.natAbs → g n = 0)
    (hm : IMul act f g h) : IMul act (sCP st act g) (sCP st act f) (sCP st act h) := by
  rw [IMul_iff] at hm ⊢
  obtain ⟨hf, hk⟩ := hm
  obtain ⟨Ng, hNg⟩ := hg
  refine ⟨⟨Ng, fun n hn => ?_⟩, fun k => ?_⟩
  · simp only [sCP]
    rw [hNg (-n) (by simpa using hn), stA_zero st hsa, act_zero hA]
  · simp only [sCP]
    rw [hk (-k)]
    have e : act k (stA st (∑ᶠ m, f m * act m (g (-k - m)))) =
        aH hA hsa k (∑ᶠ m, f m * act m (g (-k - m))) := rfl
    rw [e, map_finsum _ (fin_of_bdd f _ hf), ← finsum_comp_equiv (Equiv.subRight k)]
    apply finsum_congr
    intro m
    simp only [Equiv.subRight_apply, aH, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [stA_mul st hsm, hA.mul, ← hA.star, hA.comp, hA.comp]
    rw [show k + (m - k) = m by ring, show -k - (m - k) = -m by ring,
      show m + (k - m) = k by ring, show -(k - m) = m - k by ring]
    exact mul_comm _ _

end KW

section KW2
variable {K : Type} [NonAssocCommRing K]

def psiA : ℤ → K × K → K × K := fun m x => if m % 2 = 0 then x else (x.2, x.1)

theorem psi_ok (st : K → K) : ActOK st (psiA (K := K)) where
  add m x y := by simp only [psiA]; split_ifs <;> rfl
  mul m x y := by simp only [psiA]; split_ifs <;> rfl
  comp m n x := by simp only [psiA]; split_ifs <;> first | rfl | omega
  zero' x := by simp [psiA]
  star m x := by simp only [psiA]; split_ifs <;> rfl

theorem phi_ok (st : K → K) : ActOK st (fun (_ : ℤ) (x : K × K) => x) where
  add m x y := rfl
  mul m x y := rfl
  comp m n x := rfl
  zero' x := rfl
  star m x := rfl

end KW2

section KW3
variable {K : Type} [NonAssocCommRing K]

theorem fin_fst {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (F : ℤ → M × N)
    (h : (Function.support F).Finite) : (Function.support fun m => (F m).1).Finite :=
  h.subset (fun m hm h0 => hm (by show _ = _; simp only [h0]; rfl))

theorem fin_snd {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (F : ℤ → M × N)
    (h : (Function.support F).Finite) : (Function.support fun m => (F m).2).Finite :=
  h.subset (fun m hm h0 => hm (by show _ = _; simp only [h0]; rfl))

theorem b_mul (f g h : ℤ → K × K) (H : IMul (fun (_ : ℤ) (x : K × K) => x) f g h) :
    IMul (fun (_ : ℤ) (x : K) => x) (fun n => (f n).1) (fun n => (g n).1) (fun n => (h n).1) ∧
    IMul (fun (_ : ℤ) (x : K) => x) (fun n => (f n).2) (fun n => (g n).2) (fun n => (h n).2) := by
  rw [IMul_iff] at H
  obtain ⟨⟨N, hN⟩, hk⟩ := H
  refine ⟨(IMul_iff _ _ _ _).2 ⟨⟨N, fun n hn => by rw [hN n hn]; rfl⟩, fun k => ?_⟩,
    (IMul_iff _ _ _ _).2 ⟨⟨N, fun n hn => by rw [hN n hn]; rfl⟩, fun k => ?_⟩⟩
  · rw [hk k, fst_fs _ (fin_of_bdd _ _ ⟨N, hN⟩)]; rfl
  · rw [hk k, snd_fs _ (fin_of_bdd _ _ ⟨N, hN⟩)]; rfl

def toM2' (f : ℤ → K × K) : ((ℤ → K) × (ℤ → K)) × ((ℤ → K) × (ℤ → K)) :=
  ((fun n => (f (2 * n)).1, fun n => (f (2 * n + 1)).1),
   (fun n => (f (2 * n - 1)).2, fun n => (f (2 * n)).2))

def ofM2' (M : ((ℤ → K) × (ℤ → K)) × ((ℤ → K) × (ℤ → K))) : ℤ → K × K :=
  fun k => if k % 2 = 0 then (M.1.1 (k / 2), M.2.2 (k / 2)) else (M.1.2 (k / 2), M.2.1 ((k + 1) / 2))

noncomputable def cv (p q : ℤ → K) : ℤ → K := fun k => ∑ᶠ m, p m * q (k - m)

theorem c_mul (f g h : ℤ → K × K) (H : IMul psiA f g h) :
    ∃ p11a p11b p12a p12b p21a p21b p22a p22b : ℤ → K,
      IMul (fun (_ : ℤ) (x : K) => x) (toM2' f).1.1 (toM2' g).1.1 p11a ∧
      IMul (fun (_ : ℤ) (x : K) => x) (toM2' f).1.2 (toM2' g).2.1 p11b ∧
      (toM2' h).1.1 = (fun n => p11a n + p11b n) ∧
      IMul (fun (_ : ℤ) (x : K) => x) (toM2' f).1.1 (toM2' g).1.2 p12a ∧
      IMul (fun (_ : ℤ) (x : K) => x) (toM2' f).1.2 (toM2' g).2.2 p12b ∧
      (toM2' h).1.2 = (fun n => p12a n + p12b n) ∧
      IMul (fun (_ : ℤ) (x : K) => x) (toM2' f).2.1 (toM2' g).1.1 p21a ∧
      IMul (fun (_ : ℤ) (x : K) => x) (toM2' f).2.2 (toM2' g).2.1 p21b ∧
      (toM2' h).2.1 = (fun n => p21a n + p21b n) ∧
      IMul (fun (_ : ℤ) (x : K) => x) (toM2' f).2.1 (toM2' g).1.2 p22a ∧
      IMul (fun (_ : ℤ) (x : K) => x) (toM2' f).2.2 (toM2' g).2.2 p22b ∧
      (toM2' h).2.2 = (fun n => p22a n + p22b n) := by
  rw [IMul_iff] at H
  obtain ⟨⟨N, hN⟩, hk⟩ := H
  have b11 : ∃ N : ℕ, ∀ n : ℤ, N < n.natAbs → (toM2' f).1.1 n = 0 :=
    ⟨N, fun n hn => by simp only [toM2']; rw [hN _ (by omega)]; rfl⟩
  have b12 : ∃ N : ℕ, ∀ n : ℤ, N < n.natAbs → (toM2' f).1.2 n = 0 :=
    ⟨N, fun n hn => by simp only [toM2']; rw [hN _ (by omega)]; rfl⟩
  have b21 : ∃ N : ℕ, ∀ n : ℤ, N < n.natAbs → (toM2' f).2.1 n = 0 :=
    ⟨N, fun n hn => by simp only [toM2']; rw [hN _ (by omega)]; rfl⟩
  have b22 : ∃ N : ℕ, ∀ n : ℤ, N < n.natAbs → (toM2' f).2.2 n = 0 :=
    ⟨N, fun n hn => by simp only [toM2']; rw [hN _ (by omega)]; rfl⟩
  have hfin : ∀ k, (Function.support fun m => f m * psiA m (g (k - m))).Finite :=
    fun k => fin_of_bdd _ _ ⟨N, hN⟩
  refine ⟨cv (toM2' f).1.1 (toM2' g).1.1, cv (toM2' f).1.2 (toM2' g).2.1,
    cv (toM2' f).1.1 (toM2' g).1.2, cv (toM2' f).1.2 (toM2' g).2.2,
    cv (toM2' f).2.1 (toM2' g).1.1, cv (toM2' f).2.2 (toM2' g).2.1,
    cv (toM2' f).2.1 (toM2' g).1.2, cv (toM2' f).2.2 (toM2' g).2.2,
    (IMul_iff _ _ _ _).2 ⟨b11, fun k => rfl⟩, (IMul_iff _ _ _ _).2 ⟨b12, fun k => rfl⟩, ?_,
    (IMul_iff _ _ _ _).2 ⟨b11, fun k => rfl⟩, (IMul_iff _ _ _ _).2 ⟨b12, fun k => rfl⟩, ?_,
    (IMul_iff _ _ _ _).2 ⟨b21, fun k => rfl⟩, (IMul_iff _ _ _ _).2 ⟨b22, fun k => rfl⟩, ?_,
    (IMul_iff _ _ _ _).2 ⟨b21, fun k => rfl⟩, (IMul_iff _ _ _ _).2 ⟨b22, fun k => rfl⟩, ?_⟩
  · funext n
    simp only [toM2', cv]
    rw [hk, fst_fs _ (hfin _), fs_parity _ (fin_fst _ (hfin _))]
    congr 1 <;> apply finsum_congr <;> intro j <;> simp only [psiA]
    · rw [if_pos (by omega), show 2 * n - 2 * j = 2 * (n - j) by ring]; rfl
    · rw [if_neg (by omega), show 2 * n - (2 * j + 1) = 2 * (n - j) - 1 by ring]; rfl
  · funext n
    simp only [toM2', cv]
    rw [hk, fst_fs _ (hfin _), fs_parity _ (fin_fst _ (hfin _))]
    congr 1 <;> apply finsum_congr <;> intro j <;> simp only [psiA]
    · rw [if_pos (by omega), show 2 * n + 1 - 2 * j = 2 * (n - j) + 1 by ring]; rfl
    · rw [if_neg (by omega), show 2 * n + 1 - (2 * j + 1) = 2 * (n - j) by ring]; rfl
  · funext n
    simp only [toM2', cv]
    rw [hk, snd_fs _ (hfin _), fs_parity' _ (fin_snd _ (hfin _)), add_comm]
    congr 1 <;> apply finsum_congr <;> intro j <;> simp only [psiA]
    · rw [if_neg (by omega), show 2 * n - 1 - (2 * j - 1) = 2 * (n - j) by ring]; rfl
    · rw [if_pos (by omega), show 2 * n - 1 - 2 * j = 2 * (n - j) - 1 by ring]; rfl
  · funext n
    simp only [toM2', cv]
    rw [hk, snd_fs _ (hfin _), fs_parity' _ (fin_snd _ (hfin _)), add_comm]
    congr 1 <;> apply finsum_congr <;> intro j <;> simp only [psiA]
    · rw [if_neg (by omega), show 2 * n - (2 * j - 1) = 2 * (n - j) + 1 by ring]; rfl
    · rw [if_pos (by omega), show 2 * n - 2 * j = 2 * (n - j) by ring]; rfl

theorem c_star (st : K → K) (f : ℤ → K × K) :
    toM2' (sCP st psiA f) = ((fun k => st ((toM2' f).1.1 (-k)), fun k => st ((toM2' f).2.1 (-k))),
      (fun k => st ((toM2' f).1.2 (-k)), fun k => st ((toM2' f).2.2 (-k)))) := by
  simp only [toM2', sCP, psiA, stA]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext n <;> simp only
  · rw [if_pos (by omega), show -(2 * n) = 2 * -n by ring]
  · rw [if_neg (by omega), show -(2 * n + 1) = 2 * -n - 1 by ring]
  · rw [if_neg (by omega), show -(2 * n - 1) = 2 * -n + 1 by ring]
  · rw [if_pos (by omega), show -(2 * n) = 2 * -n by ring]

theorem p2 (hd : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0) (e : ℤ → K)
    (H : IMul (fun (_ : ℤ) (x : K) => x) e e e) :
    e = (fun _ => 0) ∨ e = (fun n => if n = 0 then 1 else 0) := by
  classical
  rw [IMul_iff] at H
  obtain ⟨⟨N, hN⟩, hk⟩ := H
  by_cases hz : ∀ n, e n = 0
  · left; funext n; exact hz n
  push Not at hz
  obtain ⟨n0, hn0⟩ := hz
  let S := (Finset.Icc (-(N:ℤ)) N).filter (fun n => e n ≠ 0)
  have memS : ∀ n, n ∈ S ↔ e n ≠ 0 := by
    intro n
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra hc
      exact h (hN n (by omega))
  have hne : S.Nonempty := ⟨n0, (memS n0).2 hn0⟩
  have hle : ∀ n, e n ≠ 0 → n ≤ S.max' hne := fun n hn => S.le_max' n ((memS n).2 hn)
  have hge : ∀ n, e n ≠ 0 → S.min' hne ≤ n := fun n hn => S.min'_le n ((memS n).2 hn)
  have hdS : e (S.max' hne) ≠ 0 := (memS _).1 (S.max'_mem hne)
  have hd'S : e (S.min' hne) ≠ 0 := (memS _).1 (S.min'_mem hne)
  have h2d : e (2 * S.max' hne) = e (S.max' hne) * e (S.max' hne) := by
    rw [hk, finsum_eq_single _ (S.max' hne)]
    · rw [show 2 * S.max' hne - S.max' hne = S.max' hne by ring]
    · intro m hm
      by_cases hem : e m = 0
      · rw [hem, zero_mul]
      have h1 : m ≤ S.max' hne := hle m hem
      have h2 : e (2 * S.max' hne - m) = 0 := by
        by_contra hc
        have := hle _ hc
        omega
      rw [h2, mul_zero]
  have h2d' : e (2 * S.min' hne) = e (S.min' hne) * e (S.min' hne) := by
    rw [hk, finsum_eq_single _ (S.min' hne)]
    · rw [show 2 * S.min' hne - S.min' hne = S.min' hne by ring]
    · intro m hm
      by_cases hem : e m = 0
      · rw [hem, zero_mul]
      have h1 : S.min' hne ≤ m := hge m hem
      have h2 : e (2 * S.min' hne - m) = 0 := by
        by_contra hc
        have := hge _ hc
        omega
      rw [h2, mul_zero]
  have hA : S.max' hne ≤ 0 := by
    have : e (2 * S.max' hne) ≠ 0 := by
      rw [h2d]; intro h; rcases hd _ _ h with h | h <;> exact hdS h
    have := hle _ this
    omega
  have hB : 0 ≤ S.min' hne := by
    have : e (2 * S.min' hne) ≠ 0 := by
      rw [h2d']; intro h; rcases hd _ _ h with h | h <;> exact hd'S h
    have := hge _ this
    omega
  have hzero : ∀ n, n ≠ 0 → e n = 0 := by
    intro n hn
    by_contra hc
    have := hle n hc
    have := hge n hc
    omega
  have h0 : e 0 * e 0 = e 0 := by
    have := hk 0
    rw [finsum_eq_single _ 0 (fun m hm => by rw [hzero m hm, zero_mul]), sub_zero] at this
    exact this.symm
  have h1 : e 0 * (e 0 - 1) = 0 := by rw [mul_sub, mul_one, h0, sub_self]
  rcases hd _ _ h1 with h | h
  · left; funext n
    by_cases hn : n = 0
    · rw [hn]; exact h
    · exact hzero n hn
  · right; funext n
    by_cases hn : n = 0
    · rw [hn, if_pos rfl]; exact sub_eq_zero.mp h
    · rw [if_neg hn]; exact hzero n hn

end KW3

theorem part1 (K : Type) [NonAssocCommRing K] (zeroK oneK : K) (addK mulK : K → K → K)
    (starK : K → K) (hz : zeroK = 0) (ho : oneK = 1) (ha : addK = fun a b => a + b)
    (hm : mulK = fun a b => a * b)
    (hss : ∀ a, starK (starK a) = a)
    (hsa : ∀ a b, starK (addK a b) = addK (starK a) (starK b))
    (hsm : ∀ a b, starK (mulK a b) = mulK (starK a) (starK b)) :
      let sumRange : {R : Type} → R → (R → R → R) → Nat → (Int → R) → R :=
        fun z a N h =>
          (List.range (2 * N + 1)).foldl (fun acc (k : Nat) => a acc (h (Int.ofNat k - Int.ofNat N))) z
      let zeroA : K × K := (zeroK, zeroK)
      let oneA : K × K := (oneK, oneK)
      let addA : (K × K) → (K × K) → (K × K) := fun x y => (addK x.1 y.1, addK x.2 y.2)
      let mulA : (K × K) → (K × K) → (K × K) := fun x y => (mulK x.1 y.1, mulK x.2 y.2)
      let starA : (K × K) → (K × K) := fun x => (starK x.1, starK x.2)
      -- Automorphisms φ = id and ψ = flip on A = K × K
      let actPhi : Int → (K × K) → (K × K) := fun _ x => x
      let actPsi : Int → (K × K) → (K × K) := fun m x => if m % 2 = 0 then x else (x.2, x.1)
      -- Finite-support predicate on ℤ → R
      let FinSupp : {R : Type} → R → (Int → R) → Prop :=
        fun z f => ∃ N : Nat, ∀ n : Int, N < n.natAbs → f n = z
      -- Crossed-product operations on finite-support functions ℤ → A
      let zeroCP : Int → K × K := fun _ => zeroA
      let oneCP : Int → K × K := fun n => if n = 0 then oneA else zeroA
      let addCP : (Int → K × K) → (Int → K × K) → (Int → K × K) :=
        fun f g n => addA (f n) (g n)
      let IsMulCP : (Int → (K × K) → (K × K)) →
          (Int → K × K) → (Int → K × K) → (Int → K × K) → Prop :=
        fun act f g h =>
          ∃ N : Nat, (∀ n : Int, N < n.natAbs → f n = zeroA) ∧
            ∀ k : Int, h k = sumRange zeroA addA N (fun m => mulA (f m) (act m (g (k - m))))
      let starCP : (Int → (K × K) → (K × K)) → (Int → K × K) → (Int → K × K) :=
        fun act f k => act k (starA (f (-k)))
      -- Laurent ring K[t, t⁻¹] operations on finite-support functions ℤ → K
      let zeroL : Int → K := fun _ => zeroK
      let oneL : Int → K := fun n => if n = 0 then oneK else zeroK
      let addL : (Int → K) → (Int → K) → (Int → K) := fun p q n => addK (p n) (q n)
      let IsMulL : (Int → K) → (Int → K) → (Int → K) → Prop :=
        fun p q r =>
          ∃ N : Nat, (∀ n : Int, N < n.natAbs → p n = zeroK) ∧
            ∀ k : Int, r k = sumRange zeroK addK N (fun m => mulK (p m) (q (k - m)))
      let starL : (Int → K) → (Int → K) := fun p k => starK (p (-k))
      -- 2×2 matrix algebra M₂(K[z, z⁻¹]) = (L × L) × (L × L)
      let L := Int → K
      let M2 := (L × L) × (L × L)
      let FinSuppM2 : M2 → Prop := fun M =>
        FinSupp zeroK M.1.1 ∧ FinSupp zeroK M.1.2 ∧ FinSupp zeroK M.2.1 ∧ FinSupp zeroK M.2.2
      let zeroM2 : M2 := ((zeroL, zeroL), (zeroL, zeroL))
      let oneM2 : M2 := ((oneL, zeroL), (zeroL, oneL))
      let addM2 : M2 → M2 → M2 := fun X Y =>
        ((addL X.1.1 Y.1.1, addL X.1.2 Y.1.2), (addL X.2.1 Y.2.1, addL X.2.2 Y.2.2))
      let IsMulM2 : M2 → M2 → M2 → Prop := fun X Y Z =>
        ∃ p11a p11b p12a p12b p21a p21b p22a p22b : L,
          IsMulL X.1.1 Y.1.1 p11a ∧ IsMulL X.1.2 Y.2.1 p11b ∧ Z.1.1 = addL p11a p11b ∧
          IsMulL X.1.1 Y.1.2 p12a ∧ IsMulL X.1.2 Y.2.2 p12b ∧ Z.1.2 = addL p12a p12b ∧
          IsMulL X.2.1 Y.1.1 p21a ∧ IsMulL X.2.2 Y.2.1 p21b ∧ Z.2.1 = addL p21a p21b ∧
          IsMulL X.2.1 Y.1.2 p22a ∧ IsMulL X.2.2 Y.2.2 p22b ∧ Z.2.2 = addL p22a p22b
      let starM2 : M2 → M2 := fun X =>
        ((starL X.1.1, starL X.2.1), (starL X.1.2, starL X.2.2))
      -- (1a) *-algebra involution laws on both crossed products A ⋊_φ ℤ and A ⋊_ψ ℤ
      ((∀ f : Int → K × K, starCP actPhi (starCP actPhi f) = f ∧
          starCP actPsi (starCP actPsi f) = f) ∧
       (∀ f g : Int → K × K,
          starCP actPhi (addCP f g) = addCP (starCP actPhi f) (starCP actPhi g) ∧
          starCP actPsi (addCP f g) = addCP (starCP actPsi f) (starCP actPsi g)) ∧
       (∀ f g h : Int → K × K,
          (FinSupp zeroA g → IsMulCP actPhi f g h →
            IsMulCP actPhi (starCP actPhi g) (starCP actPhi f) (starCP actPhi h)) ∧
          (FinSupp zeroA g → IsMulCP actPsi f g h →
            IsMulCP actPsi (starCP actPsi g) (starCP actPsi f) (starCP actPsi h)))) ∧
      -- (1b) Explicit *-algebra isomorphism A ⋊_φ ℤ ≅_* K[t, t⁻¹] × K[t, t⁻¹]
      (∃ (toProd : (Int → K × K) → L × L) (ofProd : L × L → (Int → K × K)),
        (∀ f, FinSupp zeroA f → FinSupp zeroK (toProd f).1 ∧ FinSupp zeroK (toProd f).2) ∧
        (∀ p, FinSupp zeroK p.1 → FinSupp zeroK p.2 → FinSupp zeroA (ofProd p)) ∧
        (∀ f, ofProd (toProd f) = f) ∧
        (∀ p, toProd (ofProd p) = p) ∧
        toProd zeroCP = (zeroL, zeroL) ∧
        toProd oneCP = (oneL, oneL) ∧
        (∀ f g, toProd (addCP f g) = (addL (toProd f).1 (toProd g).1, addL (toProd f).2 (toProd g).2)) ∧
        (∀ f g h, IsMulCP actPhi f g h →
          IsMulL (toProd f).1 (toProd g).1 (toProd h).1 ∧
          IsMulL (toProd f).2 (toProd g).2 (toProd h).2) ∧
        (∀ f, toProd (starCP actPhi f) = (starL (toProd f).1, starL (toProd f).2))) ∧
      -- (1c) Explicit *-algebra isomorphism A ⋊_ψ ℤ ≅_* M₂(K[z, z⁻¹])
      (∃ (toM2 : (Int → K × K) → M2) (ofM2 : M2 → (Int → K × K)),
        (∀ f, FinSupp zeroA f → FinSuppM2 (toM2 f)) ∧
        (∀ M, FinSuppM2 M → FinSupp zeroA (ofM2 M)) ∧
        (∀ f, ofM2 (toM2 f) = f) ∧
        (∀ M, toM2 (ofM2 M) = M) ∧
        toM2 zeroCP = zeroM2 ∧
        toM2 oneCP = oneM2 ∧
        (∀ f g, toM2 (addCP f g) = addM2 (toM2 f) (toM2 g)) ∧
        (∀ f g h, IsMulCP actPsi f g h →
          IsMulM2 (toM2 f) (toM2 g) (toM2 h)) ∧
        (∀ f, toM2 (starCP actPsi f) = starM2 (toM2 f))) ∧
      -- (2) Integral-domain / connectedness property of K[z, z⁻¹]
      ((∀ a b, mulK a b = zeroK → a = zeroK ∨ b = zeroK) →
       ∀ e : L, IsMulL e e e → e = zeroL ∨ e = oneL) := by
  subst hz ho ha hm
  intro sumRange zeroA oneA addA mulA starA actPhi actPsi FinSupp zeroCP oneCP addCP IsMulCP starCP
    zeroL oneL addL IsMulL starL L M2 FinSuppM2 zeroM2 oneM2 addM2 IsMulM2 starM2
  refine ⟨⟨fun f => ⟨?_, ?_⟩, fun f g => ⟨?_, ?_⟩, fun f g h => ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · exact a_inv (phi_ok starK) hss f
  · exact a_inv (psi_ok starK) hss f
  · exact a_add (phi_ok starK) hsa f g
  · exact a_add (psi_ok starK) hsa f g
  · exact a_mul (phi_ok starK) hsa hsm f g h
  · exact a_mul (psi_ok starK) hsa hsm f g h
  · refine ⟨fun f => (fun n => (f n).1, fun n => (f n).2), fun p => fun n => (p.1 n, p.2 n),
      ?_, ?_, fun f => rfl, fun p => rfl, rfl, ?_, fun f g => rfl, fun f g h H => b_mul f g h H,
      fun f => rfl⟩
    · rintro f ⟨N, hN⟩
      exact ⟨⟨N, fun n hn => by simp only; rw [hN n hn]⟩, ⟨N, fun n hn => by simp only; rw [hN n hn]⟩⟩
    · rintro p ⟨N1, h1⟩ ⟨N2, h2⟩
      exact ⟨N1 + N2, fun n hn => by simp only; rw [h1 n (by omega), h2 n (by omega)]⟩
    · refine Prod.ext ?_ ?_ <;> funext n <;> by_cases hn : n = 0 <;> simp [oneCP, oneL, oneA, zeroA, hn]
  · refine ⟨toM2', ofM2', ?_, ?_, ?_, ?_, rfl, ?_, fun f g => rfl, fun f g h H => c_mul f g h H,
      fun f => c_star starK f⟩
    · rintro f ⟨N, hN⟩
      refine ⟨⟨N, fun n hn => ?_⟩, ⟨N, fun n hn => ?_⟩, ⟨N, fun n hn => ?_⟩, ⟨N, fun n hn => ?_⟩⟩ <;>
        simp only [toM2'] <;> rw [hN _ (by omega)] <;> rfl
    · rintro M ⟨⟨N1, h1⟩, ⟨N2, h2⟩, ⟨N3, h3⟩, ⟨N4, h4⟩⟩
      refine ⟨2 * (N1 + N2 + N3 + N4) + 2, fun n hn => ?_⟩
      simp only [ofM2']
      split_ifs with hk
      · rw [h1 _ (by omega), h4 _ (by omega)]
      · rw [h2 _ (by omega), h3 _ (by omega)]
    · intro f; funext k
      simp only [ofM2', toM2']
      split_ifs with hk
      · rw [show 2 * (k / 2) = k by omega]
      · rw [show 2 * (k / 2) + 1 = k by omega, show 2 * ((k + 1) / 2) - 1 = k by omega]
    · intro M
      simp only [ofM2', toM2']
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext n <;> simp only
      · rw [if_pos (by omega), show 2 * n / 2 = n by omega]
      · rw [if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
      · rw [if_neg (by omega), show (2 * n - 1 + 1) / 2 = n by omega]
      · rw [if_pos (by omega), show 2 * n / 2 = n by omega]
    · simp only [toM2']
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext n <;>
        by_cases hn : n = 0 <;> simp [oneCP, oneM2, oneL, zeroL, oneA, zeroA, hn] <;> rw [if_neg (by omega)]
  · exact fun hd e H => p2 hd e H


def sN {B : Type} (z : B) (a : B → B → B) (N : ℕ) (h : ℕ → B) : B :=
  (List.range N).foldl (fun acc k => a acc (h k)) z

def IMM {B : Type} (z : B) (a m : B → B → B) (X Y Z : ℕ → ℕ → B) : Prop :=
  ∃ N : ℕ, (∀ i j : ℕ, N ≤ i ∨ N ≤ j → X i j = z) ∧
    ∀ i j : ℕ, Z i j = sN z a N (fun k => m (X i k) (Y k j))

def FM {B : Type} (z : B) (M : ℕ → ℕ → B) : Prop :=
  ∃ N : ℕ, ∀ i j : ℕ, N ≤ i ∨ N ≤ j → M i j = z

def mm {B : Type} (z : B) (a m : B → B → B) (N : ℕ) (X Y : ℕ → ℕ → B) : ℕ → ℕ → B :=
  fun i j => sN z a N (fun k => m (X i k) (Y k j))

section G
variable {B : Type} (z : B) (a m : B → B → B)

theorem sN_pred (P : B → Prop) (hz : P z) (hc : ∀ x y, P x → P y → P (a x y)) (h : ℕ → B)
    (hh : ∀ k, P (h k)) (N : ℕ) : P (sN z a N h) := by
  induction N with
  | zero => simpa [sN] using hz
  | succ N ih =>
    simp only [sN] at ih ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact hc _ _ ih (hh N)

theorem sN_zero (hzz : a z z = z) (h : ℕ → B) (hh : ∀ k, h k = z) (N : ℕ) : sN z a N h = z :=
  sN_pred z a (· = z) rfl (fun x y (hx : x = z) (hy : y = z) => by rw [hx, hy, hzz]) h hh N

theorem sN_single (ha1 : ∀ x, a x z = x) (ha2 : ∀ x, a z x = x) (h : ℕ → B) (i : ℕ)
    (hh : ∀ k, k ≠ i → h k = z) (N : ℕ) : sN z a N h = if i < N then h i else z := by
  induction N with
  | zero => simp [sN]
  | succ N ih =>
    simp only [sN] at ih ⊢
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hN : N = i
    · subst hN
      rw [if_neg (lt_irrefl N), if_pos (Nat.lt_succ_self N), ha2]
    · rw [hh N hN, ha1]
      split_ifs <;> first | rfl | omega

theorem FM_two (X Y : ℕ → ℕ → B) (hX : FM z X) (hY : FM z Y) :
    ∃ N, (∀ i j, N ≤ i ∨ N ≤ j → X i j = z) ∧ (∀ i j, N ≤ i ∨ N ≤ j → Y i j = z) := by
  obtain ⟨N1, h1⟩ := hX
  obtain ⟨N2, h2⟩ := hY
  exact ⟨N1 + N2, fun i j h => h1 i j (by omega), fun i j h => h2 i j (by omega)⟩

theorem mm_ok (hzz : a z z = z) (hm1 : ∀ y, m z y = z) (hm2 : ∀ x, m x z = z)
    (X Y : ℕ → ℕ → B) (N : ℕ) (hX : ∀ i j, N ≤ i ∨ N ≤ j → X i j = z)
    (hY : ∀ i j, N ≤ i ∨ N ≤ j → Y i j = z) :
    IMM z a m X Y (mm z a m N X Y) ∧ FM z (mm z a m N X Y) := by
  refine ⟨⟨N, hX, fun i j => rfl⟩, ⟨N, fun i j hij => sN_zero z a hzz _ (fun k => ?_) N⟩⟩
  rcases hij with h | h
  · rw [hX i k (Or.inl h), hm1]
  · rw [hY k j (Or.inr h), hm2]

theorem mm_predL (P : B → Prop) (hz : P z) (hc : ∀ x y, P x → P y → P (a x y))
    (hl : ∀ x y, P x → P (m x y)) (X Y : ℕ → ℕ → B) (hX : ∀ i j, P (X i j)) (N : ℕ) :
    ∀ i j, P (mm z a m N X Y i j) :=
  fun i j => sN_pred z a P hz hc _ (fun k => hl _ _ (hX i k)) N

theorem mm_predR (P : B → Prop) (hz : P z) (hc : ∀ x y, P x → P y → P (a x y))
    (hr : ∀ x y, P y → P (m x y)) (X Y : ℕ → ℕ → B) (hY : ∀ i j, P (Y i j)) (N : ℕ) :
    ∀ i j, P (mm z a m N X Y i j) :=
  fun i j => sN_pred z a P hz hc _ (fun k => hr _ _ (hY k j)) N

theorem zprod (hzz : a z z = z) (Pa Pt : B → Prop) (hPm : ∀ x y, Pa x → Pt y → m x y = z)
    (X Y : ℕ → ℕ → B) (N : ℕ) (hX : ∀ i j, N ≤ i ∨ N ≤ j → X i j = z)
    (hXa : ∀ i j, Pa (X i j)) (hYt : ∀ i j, Pt (Y i j)) : IMM z a m X Y (fun _ _ => z) :=
  ⟨N, hX, fun i j => (sN_zero z a hzz _ (fun k => hPm _ _ (hXa i k) (hYt k j)) N).symm⟩

theorem sandL (ha1 : ∀ x, a x z = x) (ha2 : ∀ x, a z x = x) (hm1 : ∀ y, m z y = z)
    (hm2 : ∀ x, m x z = z) (P Y C T : ℕ → ℕ → B) (i0 : ℕ) (y : B)
    (hY : ∀ k j, j ≠ i0 ∨ k ≠ 0 → Y k j = z) (hY0 : Y 0 i0 = y)
    (h1 : IMM z a m P Y C) (h2 : IMM z a m C T (fun _ _ => z)) (l : ℕ) :
    m (m (P 0 0) y) (T i0 l) = z := by
  have hzz : a z z = z := ha1 z
  obtain ⟨N1, hb1, hC⟩ := h1
  obtain ⟨N2, hb2, hZ⟩ := h2
  have hCm : ∀ j, j ≠ i0 → C 0 j = z := by
    intro j hj
    rw [hC]
    exact sN_zero z a hzz _ (fun k => by rw [hY k j (Or.inl hj), hm2]) N1
  have hCi : C 0 i0 = m (P 0 0) y := by
    rw [hC, sN_single z a ha1 ha2 _ 0 (fun k hk => by rw [hY k i0 (Or.inr hk), hm2])]
    split_ifs with h
    · rw [hY0]
    · rw [hb1 0 0 (Or.inl (by omega)), hm1]
  have := hZ 0 l
  rw [sN_single z a ha1 ha2 _ i0 (fun k hk => by rw [hCm k hk, hm1])] at this
  split_ifs at this with h
  · rw [← hCi]; exact this.symm
  · rw [← hCi, hb2 0 i0 (Or.inr (by omega)), hm1]

theorem sandR (ha1 : ∀ x, a x z = x) (ha2 : ∀ x, a z x = x) (hm1 : ∀ y, m z y = z)
    (hm2 : ∀ x, m x z = z) (P Y U T : ℕ → ℕ → B) (i0 : ℕ) (y : B)
    (hY : ∀ k j, j ≠ i0 ∨ k ≠ 0 → Y k j = z) (hY0 : Y 0 i0 = y)
    (h1 : IMM z a m Y T U) (h2 : IMM z a m P U (fun _ _ => z)) (l : ℕ) :
    m (P 0 0) (m y (T i0 l)) = z := by
  have hzz : a z z = z := ha1 z
  obtain ⟨N1, hb1, hU⟩ := h1
  obtain ⟨N2, hb2, hZ⟩ := h2
  have hUm : ∀ k, k ≠ 0 → U k l = z := by
    intro k hk
    rw [hU]
    exact sN_zero z a hzz _ (fun j => by rw [hY k j (Or.inr hk), hm1]) N1
  have hU0 : U 0 l = m y (T i0 l) := by
    rw [hU, sN_single z a ha1 ha2 _ i0 (fun k hk => by rw [hY 0 k (Or.inl hk), hm1])]
    split_ifs with h
    · rw [hY0]
    · rw [← hY0, hb1 0 i0 (Or.inr (by omega)), hm1]
  have := hZ 0 l
  rw [sN_single z a ha1 ha2 _ 0 (fun k hk => by rw [hUm k hk, hm2])] at this
  split_ifs at this with h
  · rw [← hU0]; exact this.symm
  · rw [hb2 0 0 (Or.inl (by omega)), hm1]

end G

theorem p3 (R : Type) (zeroR oneR : R) (addR mulR : R → R → R)
    (hassoc : ∀ a b c, addR (addR a b) c = addR a (addR b c))
    (hcomm : ∀ a b, addR a b = addR b a)
    (hz : ∀ a, addR a zeroR = a)
    (h1m : ∀ a, mulR oneR a = a)
    (hm1 : ∀ a, mulR a oneR = a)
    (h0m : ∀ a, mulR zeroR a = zeroR)
    (hm0 : ∀ a, mulR a zeroR = zeroR)
    (hl : ∀ a b c, mulR a (addR b c) = addR (mulR a b) (mulR a c))
    (hr : ∀ a b c, mulR (addR a b) c = addR (mulR a c) (mulR b c))
    (hne : oneR ≠ zeroR)
    (hcen : ∀ e : R, mulR e e = e → (∀ c, mulR e c = mulR c e) → e = zeroR ∨ e = oneR) :
      let sumNat : {B : Type} → B → (B → B → B) → Nat → (Nat → B) → B :=
        fun z a N h => (List.range N).foldl (fun acc k => a acc (h k)) z
      let FinMat : {B : Type} → B → (Nat → Nat → B) → Prop :=
        fun z M => ∃ N : Nat, ∀ i j : Nat, N ≤ i ∨ N ≤ j → M i j = z
      let IsMatMul : {B : Type} → B → (B → B → B) → (B → B → B) →
          (Nat → Nat → B) → (Nat → Nat → B) → (Nat → Nat → B) → Prop :=
        fun z a m X Y Z =>
          ∃ N : Nat, (∀ i j : Nat, N ≤ i ∨ N ≤ j → X i j = z) ∧
            ∀ i j : Nat, Z i j = sumNat z a N (fun k => m (X i k) (Y k j))
      -- Ring B₁ = R × R
      let zeroP : R × R := (zeroR, zeroR)
      let addP : (R × R) → (R × R) → (R × R) := fun x y => (addR x.1 y.1, addR x.2 y.2)
      let mulP : (R × R) → (R × R) → (R × R) := fun x y => (mulR x.1 y.1, mulR x.2 y.2)
      -- Ring B₂ = M₂(R) = (R × R) × (R × R)
      let M2R := (R × R) × (R × R)
      let zeroM : M2R := ((zeroR, zeroR), (zeroR, zeroR))
      let addM : M2R → M2R → M2R := fun X Y =>
        ((addR X.1.1 Y.1.1, addR X.1.2 Y.1.2), (addR X.2.1 Y.2.1, addR X.2.2 Y.2.2))
      let mulM : M2R → M2R → M2R := fun X Y =>
        ((addR (mulR X.1.1 Y.1.1) (mulR X.1.2 Y.2.1), addR (mulR X.1.1 Y.1.2) (mulR X.1.2 Y.2.2)),
         (addR (mulR X.2.1 Y.1.1) (mulR X.2.2 Y.2.1), addR (mulR X.2.1 Y.1.2) (mulR X.2.2 Y.2.2)))
      -- No ring isomorphism between (R × R) ⊗ M_∞ and M₂(R) ⊗ M_∞
      ¬ ∃ (Φ : (Nat → Nat → R × R) → (Nat → Nat → M2R))
          (Ψ : (Nat → Nat → M2R) → (Nat → Nat → R × R)),
          (∀ X, FinMat zeroP X → FinMat zeroM (Φ X)) ∧
          (∀ Y, FinMat zeroM Y → FinMat zeroP (Ψ Y)) ∧
          (∀ X, FinMat zeroP X → Ψ (Φ X) = X) ∧
          (∀ Y, FinMat zeroM Y → Φ (Ψ Y) = Y) ∧
          Φ (fun _ _ => zeroP) = (fun _ _ => zeroM) ∧
          (∀ X Y, FinMat zeroP X → FinMat zeroP Y →
            Φ (fun i j => addP (X i j) (Y i j)) = fun i j => addM (Φ X i j) (Φ Y i j)) ∧
          (∀ X Y Z, FinMat zeroP X → FinMat zeroP Y → FinMat zeroP Z →
            IsMatMul zeroP addP mulP X Y Z → IsMatMul zeroM addM mulM (Φ X) (Φ Y) (Φ Z)) := by
  intro sumNat FinMat IsMatMul zeroP addP mulP M2R zeroM addM mulM
  rintro ⟨Φ, Ψ, hΦf, hΨf, hΨΦ, hΦΨ, hΦ0, hΦadd, hΦmul⟩
  have hz2 : ∀ a, addR zeroR a = a := fun a => by rw [hcomm, hz]
  have P1 : ∀ x : R × R, addP x zeroP = x := fun x => by simp only [addP, zeroP, hz]
  have P2 : ∀ x : R × R, addP zeroP x = x := fun x => by simp only [addP, zeroP, hz2]
  have P3 : ∀ y : R × R, mulP zeroP y = zeroP := fun y => by simp only [mulP, zeroP, h0m]
  have P4 : ∀ x : R × R, mulP x zeroP = zeroP := fun x => by simp only [mulP, zeroP, hm0]
  have M1 : ∀ x : M2R, addM x zeroM = x := fun x => by
    obtain ⟨⟨_, _⟩, _, _⟩ := x; simp only [addM, zeroM, hz]
  have M2 : ∀ x : M2R, addM zeroM x = x := fun x => by
    obtain ⟨⟨_, _⟩, _, _⟩ := x; simp only [addM, zeroM, hz2]
  have M3 : ∀ y : M2R, mulM zeroM y = zeroM := fun y => by simp only [mulM, zeroM, h0m, hz]
  have M4 : ∀ x : M2R, mulM x zeroM = zeroM := fun x => by simp only [mulM, zeroM, hm0, hz]
  have hzP : addP zeroP zeroP = zeroP := P1 zeroP
  have hzeroF : FinMat zeroP (fun _ _ => zeroP) := ⟨0, fun _ _ _ => rfl⟩
  -- transport of sandwiches
  have hL : ∀ (A T : ℕ → ℕ → R × R) (Pa Pt : R × R → Prop), Pa zeroP →
      (∀ x y, Pa x → Pa y → Pa (addP x y)) → (∀ x y, Pa x → Pa (mulP x y)) →
      (∀ x y, Pa x → Pt y → mulP x y = zeroP) → FinMat zeroP A → FinMat zeroP T →
      (∀ i j, Pa (A i j)) → (∀ i j, Pt (T i j)) → ∀ Y, FinMat zeroM Y →
      ∃ C, IMM zeroM addM mulM (Φ A) Y C ∧ IMM zeroM addM mulM C (Φ T) (fun _ _ => zeroM) := by
    intro A T Pa Pt hPz hPc hPl hPo hA hT hAa hTt Y hY
    have hW := hΨf Y hY
    obtain ⟨N, hNA, hNW⟩ := FM_two zeroP A (Ψ Y) hA hW
    obtain ⟨h1, h2⟩ := mm_ok zeroP addP mulP hzP P3 P4 A (Ψ Y) N hNA hNW
    have hVa := mm_predL zeroP addP mulP Pa hPz hPc hPl A (Ψ Y) hAa N
    obtain ⟨N', hN'⟩ := h2
    have h3 := zprod zeroP addP mulP hzP Pa Pt hPo _ T N' hN' hVa hTt
    refine ⟨Φ (mm zeroP addP mulP N A (Ψ Y)), ?_, ?_⟩
    · have := hΦmul A (Ψ Y) _ hA hW ⟨N', hN'⟩ h1
      rw [hΦΨ Y hY] at this
      exact this
    · have := hΦmul _ T (fun _ _ => zeroP) ⟨N', hN'⟩ hT hzeroF h3
      rw [hΦ0] at this
      exact this
  have hR : ∀ (A T : ℕ → ℕ → R × R) (Pa Pt : R × R → Prop), Pt zeroP →
      (∀ x y, Pt x → Pt y → Pt (addP x y)) → (∀ x y, Pt y → Pt (mulP x y)) →
      (∀ x y, Pa x → Pt y → mulP x y = zeroP) → FinMat zeroP A → FinMat zeroP T →
      (∀ i j, Pa (A i j)) → (∀ i j, Pt (T i j)) → ∀ Y, FinMat zeroM Y →
      ∃ U, IMM zeroM addM mulM Y (Φ T) U ∧ IMM zeroM addM mulM (Φ A) U (fun _ _ => zeroM) := by
    intro A T Pa Pt hPz hPc hPr hPo hA hT hAa hTt Y hY
    have hW := hΨf Y hY
    obtain ⟨N, hNW, hNT⟩ := FM_two zeroP (Ψ Y) T hW hT
    obtain ⟨h1, h2⟩ := mm_ok zeroP addP mulP hzP P3 P4 (Ψ Y) T N hNW hNT
    have hUt := mm_predR zeroP addP mulP Pt hPz hPc hPr (Ψ Y) T hTt N
    obtain ⟨NA, hNA⟩ := hA
    have h3 := zprod zeroP addP mulP hzP Pa Pt hPo A _ NA hNA hAa hUt
    refine ⟨Φ (mm zeroP addP mulP N (Ψ Y) T), ?_, ?_⟩
    · have := hΦmul (Ψ Y) T _ hW hT h2 h1
      rw [hΦΨ Y hY] at this
      exact this
    · have := hΦmul A _ (fun _ _ => zeroP) ⟨NA, hNA⟩ h2 hzeroF h3
      rw [hΦ0] at this
      exact this
  -- predicates
  let Q1 : R × R → Prop := fun x => x.2 = zeroR
  let Q2 : R × R → Prop := fun x => x.1 = zeroR
  have q1z : Q1 zeroP := rfl
  have q2z : Q2 zeroP := rfl
  have q1c : ∀ x y, Q1 x → Q1 y → Q1 (addP x y) := fun x y hx hy => by
    simp only [Q1, addP] at hx hy ⊢; rw [hx, hy, hz]
  have q2c : ∀ x y, Q2 x → Q2 y → Q2 (addP x y) := fun x y hx hy => by
    simp only [Q2, addP] at hx hy ⊢; rw [hx, hy, hz]
  have q1l : ∀ x y, Q1 x → Q1 (mulP x y) := fun x y hx => by
    simp only [Q1, mulP] at hx ⊢; rw [hx, h0m]
  have q2l : ∀ x y, Q2 x → Q2 (mulP x y) := fun x y hx => by
    simp only [Q2, mulP] at hx ⊢; rw [hx, h0m]
  have q1r : ∀ x y, Q1 y → Q1 (mulP x y) := fun x y hy => by
    simp only [Q1, mulP] at hy ⊢; rw [hy, hm0]
  have q2r : ∀ x y, Q2 y → Q2 (mulP x y) := fun x y hy => by
    simp only [Q2, mulP] at hy ⊢; rw [hy, hm0]
  have q12 : ∀ x y, Q1 x → Q2 y → mulP x y = zeroP := fun x y hx hy => by
    simp only [Q1, Q2, mulP, zeroP] at hx hy ⊢; rw [hx, hy, hm0, h0m]
  have q21 : ∀ x y, Q2 x → Q1 y → mulP x y = zeroP := fun x y hx hy => by
    simp only [Q1, Q2, mulP, zeroP] at hx hy ⊢; rw [hx, hy, hm0, h0m]
  -- single-entry matrices
  let Sg : ℕ → M2R → ℕ → ℕ → M2R := fun i0 y k j => if k = 0 ∧ j = i0 then y else zeroM
  have Sgf : ∀ i0 y, FinMat zeroM (Sg i0 y) := fun i0 y =>
    ⟨i0 + 1, fun k j h => by simp only [Sg]; rw [if_neg (by omega)]⟩
  have Sgz : ∀ i0 y k j, j ≠ i0 ∨ k ≠ 0 → Sg i0 y k j = zeroM := fun i0 y k j h => by
    simp only [Sg]; rw [if_neg (by tauto)]
  have Sg0 : ∀ i0 y, Sg i0 y 0 i0 = y := fun i0 y => by simp [Sg]
  -- the splitting of Ψ E
  let E : ℕ → ℕ → M2R := fun i j => if i = 0 ∧ j = 0 then ((oneR, zeroR), (zeroR, oneR)) else zeroM
  have hEf : FinMat zeroM E := ⟨1, fun i j h => by simp only [E]; rw [if_neg (by omega)]⟩
  obtain ⟨NX, hNX⟩ := hΨf E hEf
  let X1 : ℕ → ℕ → R × R := fun i j => ((Ψ E i j).1, zeroR)
  let X2 : ℕ → ℕ → R × R := fun i j => (zeroR, (Ψ E i j).2)
  have hX1f : FinMat zeroP X1 := ⟨NX, fun i j h => by simp only [X1]; rw [hNX i j h]⟩
  have hX2f : FinMat zeroP X2 := ⟨NX, fun i j h => by simp only [X2]; rw [hNX i j h]⟩
  have hX1q : ∀ i j, Q1 (X1 i j) := fun i j => rfl
  have hX2q : ∀ i j, Q2 (X2 i j) := fun i j => rfl
  have hsplit : (fun i j => addP (X1 i j) (X2 i j)) = Ψ E := by
    funext i j; simp only [addP, X1, X2, hz, hz2]
  have hE : E = fun i j => addM (Φ X1 i j) (Φ X2 i j) := by
    rw [← hΦadd X1 X2 hX1f hX2f, hsplit]; exact (hΦΨ E hEf).symm
  have hsum : addR (Φ X1 0 0).1.1 (Φ X2 0 0).1.1 = oneR := by
    have := congrArg (fun t : M2R => t.1.1) (congrFun (congrFun hE 0) 0)
    simp only [E, addM, and_self, if_true] at this
    exact this.symm
  -- scalar relations
  have rel1 : ∀ r, mulR (mulR (Φ X1 0 0).1.1 r) (Φ X2 0 0).1.1 = zeroR := by
    intro r
    obtain ⟨C, h1, h2⟩ := hL X1 X2 Q1 Q2 q1z q1c q1l q12 hX1f hX2f hX1q hX2q _
      (Sgf 0 ((r, zeroR), (zeroR, zeroR)))
    have := sandL zeroM addM mulM M1 M2 M3 M4 _ _ C _ 0 _ (Sgz 0 _) (Sg0 0 _) h1 h2 0
    have := congrArg (fun t : M2R => t.1.1) this
    simpa only [mulM, zeroM, hm0, h0m, hz, hz2] using this
  have rel2 : ∀ r, mulR (Φ X1 0 0).1.1 (mulR r (Φ X2 0 0).1.1) = zeroR := by
    intro r
    obtain ⟨U, h1, h2⟩ := hR X1 X2 Q1 Q2 q2z q2c q2r q12 hX1f hX2f hX1q hX2q _
      (Sgf 0 ((r, zeroR), (zeroR, zeroR)))
    have := sandR zeroM addM mulM M1 M2 M3 M4 _ _ U _ 0 _ (Sgz 0 _) (Sg0 0 _) h1 h2 0
    have := congrArg (fun t : M2R => t.1.1) this
    simpa only [mulM, zeroM, hm0, h0m, hz, hz2] using this
  have rel3 : ∀ r, mulR (mulR (Φ X2 0 0).1.1 r) (Φ X1 0 0).1.1 = zeroR := by
    intro r
    obtain ⟨C, h1, h2⟩ := hL X2 X1 Q2 Q1 q2z q2c q2l q21 hX2f hX1f hX2q hX1q _
      (Sgf 0 ((r, zeroR), (zeroR, zeroR)))
    have := sandL zeroM addM mulM M1 M2 M3 M4 _ _ C _ 0 _ (Sgz 0 _) (Sg0 0 _) h1 h2 0
    have := congrArg (fun t : M2R => t.1.1) this
    simpa only [mulM, zeroM, hm0, h0m, hz, hz2] using this
  have rel4 : ∀ r, mulR (Φ X2 0 0).1.1 (mulR r (Φ X1 0 0).1.1) = zeroR := by
    intro r
    obtain ⟨U, h1, h2⟩ := hR X2 X1 Q2 Q1 q1z q1c q1r q21 hX2f hX1f hX2q hX1q _
      (Sgf 0 ((r, zeroR), (zeroR, zeroR)))
    have := sandR zeroM addM mulM M1 M2 M3 M4 _ _ U _ 0 _ (Sgz 0 _) (Sg0 0 _) h1 h2 0
    have := congrArg (fun t : M2R => t.1.1) this
    simpa only [mulM, zeroM, hm0, h0m, hz, hz2] using this
  -- central idempotent
  have hidem : mulR (Φ X1 0 0).1.1 (Φ X1 0 0).1.1 = (Φ X1 0 0).1.1 := by
    have h := rel1 oneR
    rw [hm1] at h
    calc mulR (Φ X1 0 0).1.1 (Φ X1 0 0).1.1
        = addR (mulR (Φ X1 0 0).1.1 (Φ X1 0 0).1.1) (mulR (Φ X1 0 0).1.1 (Φ X2 0 0).1.1) := by
          rw [h, hz]
      _ = mulR (Φ X1 0 0).1.1 (addR (Φ X1 0 0).1.1 (Φ X2 0 0).1.1) := (hl _ _ _).symm
      _ = _ := by rw [hsum, hm1]
  have hcomm' : ∀ c, mulR (Φ X1 0 0).1.1 c = mulR c (Φ X1 0 0).1.1 := by
    intro c
    have e1 : mulR (Φ X1 0 0).1.1 c = mulR (Φ X1 0 0).1.1 (mulR c (Φ X1 0 0).1.1) := by
      calc mulR (Φ X1 0 0).1.1 c = mulR (Φ X1 0 0).1.1 (mulR c oneR) := by rw [hm1]
        _ = mulR (Φ X1 0 0).1.1 (mulR c (addR (Φ X1 0 0).1.1 (Φ X2 0 0).1.1)) := by rw [hsum]
        _ = _ := by rw [hl, hl, rel2, hz]
    have e2 : mulR c (Φ X1 0 0).1.1 = mulR (Φ X1 0 0).1.1 (mulR c (Φ X1 0 0).1.1) := by
      calc mulR c (Φ X1 0 0).1.1 = mulR oneR (mulR c (Φ X1 0 0).1.1) := by rw [h1m]
        _ = mulR (addR (Φ X1 0 0).1.1 (Φ X2 0 0).1.1) (mulR c (Φ X1 0 0).1.1) := by rw [hsum]
        _ = _ := by rw [hr, rel4, hz]
    exact e1.trans e2.symm
  -- the final step
  have hfin : ∀ (A T : ℕ → ℕ → R × R) (Pa Pt : R × R → Prop), Pa zeroP →
      (∀ x y, Pa x → Pa y → Pa (addP x y)) → (∀ x y, Pa x → Pa (mulP x y)) →
      (∀ x y, Pa x → Pt y → mulP x y = zeroP) → FinMat zeroP A → FinMat zeroP T →
      (∀ i j, Pa (A i j)) → (∀ i j, Pt (T i j)) → (Φ A 0 0).1.1 = oneR → T = fun _ _ => zeroP := by
    intro A T Pa Pt hPz hPc hPl hPo hA hT hAa hTt hone
    have hΦT : Φ T = Φ (fun _ _ => zeroP) := by
      rw [hΦ0]
      funext i l
      obtain ⟨C, h1, h2⟩ := hL A T Pa Pt hPz hPc hPl hPo hA hT hAa hTt _
        (Sgf i ((oneR, zeroR), (zeroR, zeroR)))
      have k1 := sandL zeroM addM mulM M1 M2 M3 M4 _ _ C _ i _ (Sgz i _) (Sg0 i _) h1 h2 l
      obtain ⟨C', h1', h2'⟩ := hL A T Pa Pt hPz hPc hPl hPo hA hT hAa hTt _
        (Sgf i ((zeroR, oneR), (zeroR, zeroR)))
      have k2 := sandL zeroM addM mulM M1 M2 M3 M4 _ _ C' _ i _ (Sgz i _) (Sg0 i _) h1' h2' l
      have a1 := congrArg (fun t : M2R => t.1.1) k1
      have a2 := congrArg (fun t : M2R => t.1.2) k1
      have a3 := congrArg (fun t : M2R => t.1.1) k2
      have a4 := congrArg (fun t : M2R => t.1.2) k2
      simp only [mulM, zeroM, hm0, h0m, hz, hz2, hm1, hone, h1m] at a1 a2 a3 a4
      exact Prod.ext (Prod.ext a1 a2) (Prod.ext a3 a4)
    rw [← hΨΦ T hT, hΦT, hΨΦ _ hzeroF]
  rcases hcen _ hidem hcomm' with h0 | h0
  · have ha' : (Φ X2 0 0).1.1 = oneR := by rw [← hsum, h0, hz2]
    let Z : ℕ → ℕ → R × R := fun i j => if i = 0 ∧ j = 0 then (oneR, zeroR) else zeroP
    have hZf : FinMat zeroP Z := ⟨1, fun i j h => by simp only [Z]; rw [if_neg (by omega)]⟩
    have hZq : ∀ i j, Q1 (Z i j) := fun i j => by
      simp only [Z, Q1]; split_ifs <;> rfl
    have := hfin X2 Z Q2 Q1 q2z q2c q2l q21 hX2f hZf hX2q hZq ha'
    have := congrFun (congrFun this 0) 0
    simp only [Z, and_self, if_true, zeroP, Prod.mk.injEq] at this
    exact hne this.1
  · let Z : ℕ → ℕ → R × R := fun i j => if i = 0 ∧ j = 0 then (zeroR, oneR) else zeroP
    have hZf : FinMat zeroP Z := ⟨1, fun i j h => by simp only [Z]; rw [if_neg (by omega)]⟩
    have hZq : ∀ i j, Q2 (Z i j) := fun i j => by
      simp only [Z, Q2]; split_ifs <;> rfl
    have := hfin X1 Z Q1 Q2 q1z q1c q1l q12 hX1f hZf hX1q hZq h0
    have := congrFun (congrFun this 0) 0
    simp only [Z, and_self, if_true, zeroP, Prod.mk.injEq] at this
    exact hne this.2


theorem p4 (S : Type) (zeroS : S) (addS mulS : S → S → S) (IsClosed : (S → Prop) → Prop) (e₀ : S)
    (hz1 : ∀ a, addS a zeroS = a) (hz2 : ∀ a, addS zeroS a = a)
    (hass : ∀ a b c, mulS (mulS a b) c = mulS a (mulS b c))
    (hl : ∀ a b c, mulS a (addS b c) = addS (mulS a b) (mulS a c))
    (hr : ∀ a b c, mulS (addS a b) c = addS (mulS a c) (mulS b c))
    (he : mulS e₀ e₀ = e₀)
    (hcorner : ∀ a : S, mulS e₀ a = a → mulS a e₀ = a → mulS a a = a →
        (∀ c : S, mulS e₀ c = c → mulS c e₀ = c → mulS a c = mulS c a) → a = zeroS ∨ a = e₀)
    (hdense : ∀ I : S → Prop, IsClosed I → (∀ x y, I x → I (mulS x y) ∧ I (mulS y x)) →
        I e₀ → ∀ x : S, I x)
    (I J : S → Prop) (hIc : IsClosed I) (hJc : IsClosed J)
    (hI : ∀ x y, I x → I (mulS x y) ∧ I (mulS y x))
    (hJ : ∀ x y, J x → J (mulS x y) ∧ J (mulS y x))
    (hIJ : ∀ x, I x → J x → x = zeroS)
    (hsum : ∀ x, ∃ a b, I a ∧ J b ∧ x = addS a b) :
    (∀ x, I x → x = zeroS) ∨ (∀ x, J x → x = zeroS) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hsum e₀
  have IJ0 : ∀ x y, I x → J y → mulS x y = zeroS ∧ mulS y x = zeroS := fun x y hx hy =>
    ⟨hIJ _ (hI x y hx).1 (hJ y x hy).2, hIJ _ (hI x y hx).2 (hJ y x hy).1⟩
  have hba : mulS b a = zeroS := (IJ0 a b ha hb).2
  have hab' : mulS a b = zeroS := (IJ0 a b ha hb).1
  have hI0 : I zeroS := by rw [← hba]; exact (hI a b ha).2
  have hJ0 : J zeroS := by rw [← hba]; exact (hJ b a hb).1
  have hm0 : ∀ y, mulS y zeroS = zeroS := fun y => hIJ _ (hI _ y hI0).2 (hJ _ y hJ0).2
  have hea : mulS e₀ a = mulS a a := by rw [hab, hr, hba, hz1]
  have hae : mulS a e₀ = mulS a a := by rw [hab, hl, hab', hz1]
  have he2 : e₀ = addS (mulS a a) (mulS b b) := by
    calc e₀ = mulS e₀ e₀ := he.symm
      _ = mulS (addS a b) (addS a b) := by rw [hab]
      _ = _ := by rw [hl, hr, hr, hba, hab', hz1, hz2]
  have hpa : mulS (mulS a a) a = mulS a a := by
    have : mulS e₀ a = mulS (mulS a a) a := by
      calc mulS e₀ a = mulS (addS (mulS a a) (mulS b b)) a := by rw [← he2]
        _ = _ := by rw [hr, hass b b a, hba, hm0, hz1]
    rw [← this, hea]
  have hpp : mulS (mulS a a) (mulS a a) = mulS a a := by rw [← hass, hpa, hpa]
  have hep : mulS e₀ (mulS a a) = mulS a a := by rw [← hass, hea, hpa]
  have hpe : mulS (mulS a a) e₀ = mulS a a := by rw [hass, hae, ← hass, hpa]
  have pI : I (mulS a a) := (hI a a ha).1
  have hcen : ∀ c : S, mulS e₀ c = c → mulS c e₀ = c →
      mulS (mulS a a) c = mulS c (mulS a a) := by
    intro c hc1 hc2
    have h1 : mulS (mulS a a) c = mulS (mulS (mulS a a) c) a := by
      calc mulS (mulS a a) c = mulS (mulS a a) (mulS c e₀) := by rw [hc2]
        _ = mulS (mulS (mulS a a) c) e₀ := (hass _ _ _).symm
        _ = mulS (mulS (mulS a a) c) (addS a b) := by rw [← hab]
        _ = addS (mulS (mulS (mulS a a) c) a) (mulS (mulS (mulS a a) c) b) := hl _ _ _
        _ = _ := by rw [(IJ0 _ _ (hI _ c pI).1 hb).1, hz1]
    have hca : mulS c a = mulS c (mulS a a) := by
      calc mulS c a = mulS (mulS c e₀) a := by rw [hc2]
        _ = _ := by rw [hass, hea]
    have hac : mulS a c = mulS (mulS a a) c := by
      calc mulS a c = mulS a (mulS e₀ c) := by rw [hc1]
        _ = _ := by rw [← hass, hae]
    have h2 : mulS c (mulS a a) = mulS a (mulS c (mulS a a)) := by
      calc mulS c (mulS a a) = mulS e₀ (mulS c (mulS a a)) := by rw [← hass e₀ c, hc1]
        _ = mulS (addS a b) (mulS c (mulS a a)) := by rw [← hab]
        _ = addS (mulS a (mulS c (mulS a a))) (mulS b (mulS c (mulS a a))) := hr _ _ _
        _ = _ := by rw [(IJ0 _ _ (hI _ c pI).2 hb).2, hz1]
    calc mulS (mulS a a) c = mulS (mulS (mulS a a) c) a := h1
      _ = mulS (mulS a a) (mulS c a) := hass _ _ _
      _ = mulS (mulS a a) (mulS c (mulS a a)) := by rw [hca]
      _ = mulS (mulS (mulS a a) c) (mulS a a) := (hass _ _ _).symm
      _ = mulS (mulS a c) (mulS a a) := by rw [hac]
      _ = mulS a (mulS c (mulS a a)) := hass _ _ _
      _ = mulS c (mulS a a) := h2.symm
  rcases hcorner _ hep hpe hpp hcen with h0 | h0
  · have hJe : J e₀ := by rw [he2, h0, hz2]; exact (hJ b b hb).1
    have hall := hdense J hJc hJ hJe
    exact Or.inl fun x hx => hIJ x hx (hall x)
  · have hIe : I e₀ := by rw [← h0]; exact pI
    have hall := hdense I hIc hI hIe
    exact Or.inr fun x hx => hIJ x (hall x) hx


theorem mul_zero_raw (K : Type) (zeroK : K) (addK mulK : K → K → K) (negK : K → K)
    (h1 : ∀ a b c, addK (addK a b) c = addK a (addK b c))
    (h3 : ∀ a, addK a zeroK = a) (h4 : ∀ a, addK a (negK a) = zeroK)
    (h7 : ∀ a b c, mulK a (addK b c) = addK (mulK a b) (mulK a c)) (a : K) :
    mulK a zeroK = zeroK := by
  have e : mulK a zeroK = addK (mulK a zeroK) (mulK a zeroK) := by rw [← h7, h3]
  calc mulK a zeroK = addK (mulK a zeroK) zeroK := (h3 _).symm
    _ = addK (mulK a zeroK) (addK (mulK a zeroK) (negK (mulK a zeroK))) := by rw [h4]
    _ = addK (addK (mulK a zeroK) (mulK a zeroK)) (negK (mulK a zeroK)) := (h1 _ _ _).symm
    _ = addK (mulK a zeroK) (negK (mulK a zeroK)) := by rw [← e]
    _ = zeroK := h4 _

def mkR (K : Type) (zeroK oneK : K) (addK mulK : K → K → K) (negK : K → K)
    (h1 : ∀ a b c, addK (addK a b) c = addK a (addK b c))
    (h2 : ∀ a b, addK a b = addK b a)
    (h3 : ∀ a, addK a zeroK = a)
    (h4 : ∀ a, addK a (negK a) = zeroK)
    (h5 : ∀ a b, mulK a b = mulK b a)
    (h6 : ∀ a, mulK a oneK = a)
    (h7 : ∀ a b c, mulK a (addK b c) = addK (mulK a b) (mulK a c)) : NonAssocCommRing K where
  add := addK
  zero := zeroK
  neg := negK
  mul := mulK
  one := oneK
  add_assoc := h1
  zero_add a := by show addK zeroK a = a; rw [h2, h3]
  add_zero := h3
  nsmul := @nsmulRec K ⟨zeroK⟩ ⟨addK⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec K ⟨zeroK⟩ ⟨addK⟩ ⟨negK⟩ (@nsmulRec K ⟨zeroK⟩ ⟨addK⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by show addK (negK a) a = zeroK; rw [h2, h4]
  add_comm := h2
  left_distrib := h7
  right_distrib a b c := by
    show mulK (addK a b) c = addK (mulK a c) (mulK b c); rw [h5, h7, h5 c a, h5 c b]
  zero_mul a := by show mulK zeroK a = zeroK; rw [h5]; exact mul_zero_raw K zeroK addK mulK negK h1 h3 h4 h7 a
  mul_zero a := mul_zero_raw K zeroK addK mulK negK h1 h3 h4 h7 a
  one_mul a := by show mulK oneK a = a; rw [h5, h6]
  mul_one := h6
  mul_comm := h5

end OMA.X410220

theorem OMA.solution : type_of% @OMA.S_mo_410220.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ zeroK oneK addK mulK negK starK h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    let _ : NonAssocCommRing K := OMA.X410220.mkR K zeroK oneK addK mulK negK h1 h2 h3 h4 h5 h6 h7
    exact OMA.X410220.part1 K zeroK oneK addK mulK starK rfl rfl rfl rfl h8 h9 h10
  · intro R zeroR oneR addR mulR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact OMA.X410220.p3 R zeroR oneR addR mulR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  · intro S zeroS addS mulS IsClosed e₀ h1 h2 h3 h4 h5 h6 h7 h8
    exact OMA.X410220.p4 S zeroS addS mulS IsClosed e₀ h1 h2 h3 h4 h5 h6 h7 h8
