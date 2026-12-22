import OMAStatements.S_mo_323371
import Mathlib

namespace Mo323371Disproof

open OMA.S_mo_323371

structure Alg where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

lemma Alg.ext {u v : Alg} (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) (hd : u.d = v.d) :
    u = v := by cases u; cases v; congr

instance : Zero Alg := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Alg := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Alg := ⟨fun u v => ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d⟩⟩
instance : Neg Alg := ⟨fun u => ⟨-u.a, -u.b, -u.c, -u.d⟩⟩
instance : Sub Alg := ⟨fun u v => ⟨u.a - v.a, u.b - v.b, u.c - v.c, u.d - v.d⟩⟩
instance : Mul Alg := ⟨fun u v =>
  ⟨u.a * v.a,
   u.a * v.b + u.b * v.a,
   u.a * v.c + u.c * v.a,
   u.a * v.d + u.d * v.a + 2 * u.b * v.b + u.b * v.c - u.c * v.b + u.c * v.c⟩⟩

@[simp] lemma zero_a : (0 : Alg).a = 0 := rfl
@[simp] lemma zero_b : (0 : Alg).b = 0 := rfl
@[simp] lemma zero_c : (0 : Alg).c = 0 := rfl
@[simp] lemma zero_d : (0 : Alg).d = 0 := rfl
@[simp] lemma one_a : (1 : Alg).a = 1 := rfl
@[simp] lemma one_b : (1 : Alg).b = 0 := rfl
@[simp] lemma one_c : (1 : Alg).c = 0 := rfl
@[simp] lemma one_d : (1 : Alg).d = 0 := rfl
@[simp] lemma add_a (u v : Alg) : (u + v).a = u.a + v.a := rfl
@[simp] lemma add_b (u v : Alg) : (u + v).b = u.b + v.b := rfl
@[simp] lemma add_c (u v : Alg) : (u + v).c = u.c + v.c := rfl
@[simp] lemma add_d (u v : Alg) : (u + v).d = u.d + v.d := rfl
@[simp] lemma neg_a (u : Alg) : (-u).a = -u.a := rfl
@[simp] lemma neg_b (u : Alg) : (-u).b = -u.b := rfl
@[simp] lemma neg_c (u : Alg) : (-u).c = -u.c := rfl
@[simp] lemma neg_d (u : Alg) : (-u).d = -u.d := rfl
@[simp] lemma sub_a (u v : Alg) : (u - v).a = u.a - v.a := rfl
@[simp] lemma sub_b (u v : Alg) : (u - v).b = u.b - v.b := rfl
@[simp] lemma sub_c (u v : Alg) : (u - v).c = u.c - v.c := rfl
@[simp] lemma sub_d (u v : Alg) : (u - v).d = u.d - v.d := rfl
@[simp] lemma mul_a (u v : Alg) : (u * v).a = u.a * v.a := rfl
@[simp] lemma mul_b (u v : Alg) : (u * v).b = u.a * v.b + u.b * v.a := rfl
@[simp] lemma mul_c (u v : Alg) : (u * v).c = u.a * v.c + u.c * v.a := rfl
@[simp] lemma mul_d (u v : Alg) :
    (u * v).d = u.a * v.d + u.d * v.a + 2 * u.b * v.b + u.b * v.c - u.c * v.b + u.c * v.c := rfl

instance : Ring Alg where
  add_assoc u v w := by apply Alg.ext <;> simp <;> ring
  zero_add u := by apply Alg.ext <;> simp
  add_zero u := by apply Alg.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg u v := by apply Alg.ext <;> simp <;> ring
  neg_add_cancel u := by apply Alg.ext <;> simp
  add_comm u v := by apply Alg.ext <;> simp <;> ring
  mul_assoc u v w := by apply Alg.ext <;> simp <;> ring
  one_mul u := by apply Alg.ext <;> simp
  mul_one u := by apply Alg.ext <;> simp
  left_distrib u v w := by apply Alg.ext <;> simp <;> ring
  right_distrib u v w := by apply Alg.ext <;> simp <;> ring
  zero_mul u := by apply Alg.ext <;> simp
  mul_zero u := by apply Alg.ext <;> simp

instance : SMul ℚ Alg := ⟨fun q u => ⟨q * u.a, q * u.b, q * u.c, q * u.d⟩⟩

@[simp] lemma qsmul_a (q : ℚ) (u : Alg) : (q • u).a = q * u.a := rfl
@[simp] lemma qsmul_b (q : ℚ) (u : Alg) : (q • u).b = q * u.b := rfl
@[simp] lemma qsmul_c (q : ℚ) (u : Alg) : (q • u).c = q * u.c := rfl
@[simp] lemma qsmul_d (q : ℚ) (u : Alg) : (q • u).d = q * u.d := rfl

instance : Algebra ℚ Alg where
  algebraMap :=
    { toFun := fun q => ⟨q, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun x y => by apply Alg.ext <;> simp
      map_zero' := rfl
      map_add' := fun x y => by apply Alg.ext <;> simp }
  commutes' q u := by apply Alg.ext <;> simp <;> ring
  smul_def' q u := by apply Alg.ext <;> simp <;> ring

@[simp] lemma algebraMap_a (q : ℚ) : (algebraMap ℚ Alg q).a = q := rfl
@[simp] lemma algebraMap_b (q : ℚ) : (algebraMap ℚ Alg q).b = 0 := rfl
@[simp] lemma algebraMap_c (q : ℚ) : (algebraMap ℚ Alg q).c = 0 := rfl
@[simp] lemma algebraMap_d (q : ℚ) : (algebraMap ℚ Alg q).d = 0 := rfl

def algEquivFin4 : Alg ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun u := ![u.a, u.b, u.c, u.d]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' q u := by ext i; fin_cases i <;> simp
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv u := by apply Alg.ext <;> simp
  right_inv f := by ext i; fin_cases i <;> simp

instance : Module.Finite ℚ Alg :=
  Module.Finite.equiv algEquivFin4.symm

lemma finrank_alg : Module.finrank ℚ Alg = 4 := by
  rw [LinearEquiv.finrank_eq algEquivFin4, Module.finrank_fin_fun]

lemma isFrobenius_alg : IsFrobeniusAlgebra ℚ Alg := by
  refine ⟨{ toFun := fun u => u.d
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }, ?_, ?_⟩
  · intro u hu
    have h1 := hu ⟨0, 0, 0, 1⟩
    have h2 := hu ⟨1, 0, 0, 0⟩
    have h3 := hu ⟨0, 1, 0, 0⟩
    have h4 := hu ⟨0, 0, 1, 0⟩
    simp at h1 h2 h3 h4
    apply Alg.ext <;> simp <;> linarith
  · intro u hu
    have h1 := hu ⟨0, 0, 0, 1⟩
    have h2 := hu ⟨1, 0, 0, 0⟩
    have h3 := hu ⟨0, 1, 0, 0⟩
    have h4 := hu ⟨0, 0, 1, 0⟩
    simp at h1 h2 h3 h4
    apply Alg.ext <;> simp <;> linarith

lemma mul_rad_three (u v w : Alg) (hu : u.a = 0) (hv : v.a = 0) (hw : w.a = 0) :
    u * v * w = 0 := by
  apply Alg.ext <;> simp [hu, hv, hw]

lemma isSuperfluous_of_subset_rad {r : ℕ} (K : Submodule Alg (Fin r → Alg))
    (hK : ∀ v ∈ K, ∀ i, (v i).a = 0) : IsSuperfluous K := by
  intro L hKL
  have hsingle : ∀ i : Fin r, Pi.single i (1 : Alg) ∈ L := by
    have hdecomp : ∀ i : Fin r, ∃ k ∈ K, ∃ l ∈ L, k + l = Pi.single i (1 : Alg) := by
      intro i
      have hmem : Pi.single i (1 : Alg) ∈ K ⊔ L := by rw [hKL]; trivial
      exact Submodule.mem_sup.mp hmem
    choose k hk l hl hkl using hdecomp
    let N : Matrix (Fin r) (Fin r) Alg := fun i j => k i j
    have hNa : ∀ i j, (N i j).a = 0 := fun i j => hK (k i) (hk i) j
    have hN2a : ∀ i j, ((N * N) i j).a = 0 := by
      intro i j
      simp [Matrix.mul_apply]
      have : ∀ x : Fin r, (N i x * N x j).a = 0 := fun x => by simp [hNa i x, hNa x j]
      have hsum : ∀ (s : Finset (Fin r)) (f : Fin r → Alg),
          (∀ x ∈ s, (f x).a = 0) → (∑ x ∈ s, f x).a = 0 := by
        intro s f hf
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s has ih =>
          rw [Finset.sum_cons, add_a, hf a (Finset.mem_cons_self _ _),
            ih (fun x hx => hf x (Finset.mem_cons_of_mem hx)), zero_add]
      exact hsum Finset.univ _ (fun x _ => this x)
    have hN3 : N * N * N = 0 := by
      funext i j
      simp only [Matrix.mul_apply, Matrix.zero_apply]
      have hterm : ∀ x y : Fin r, N i y * N y x * N x j = 0 :=
        fun x y => mul_rad_three _ _ _ (hNa i y) (hNa y x) (hNa x j)
      calc
        ∑ x : Fin r, (∑ y : Fin r, N i y * N y x) * N x j
            = ∑ x : Fin r, ∑ y : Fin r, N i y * N y x * N x j := by
                simp only [Finset.sum_mul]
        _ = 0 := by simp [hterm]
    have hinv : (1 + N + N * N) * (1 - N) = (1 : Matrix (Fin r) (Fin r) Alg) := by
      have h1 : (1 + N + N * N) * (1 - N) = 1 - N * N * N := by
        noncomm_ring
      rw [h1, hN3, sub_zero]
    intro i
    have hsum_mem : (∑ j : Fin r, (1 + N + N * N) i j • l j) ∈ L :=
      L.sum_mem (fun j _ => L.smul_mem _ (hl j))
    have heq : (∑ j : Fin r, (1 + N + N * N) i j • l j) = Pi.single i (1 : Alg) := by
      funext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hl_eq : ∀ j : Fin r, l j m = (1 - N) j m := by
        intro j
        have h1 : k j m + l j m = (Pi.single (M := fun _ : Fin r => Alg) j (1 : Alg)) m := by
          rw [← Pi.add_apply, hkl j]
        have h2 : l j m = (Pi.single (M := fun _ : Fin r => Alg) j (1 : Alg)) m - k j m := eq_sub_of_add_eq' h1
        rw [h2, show (1 - N) j m = (1 : Matrix (Fin r) (Fin r) Alg) j m - N j m from rfl]
        by_cases hjm : j = m
        · subst hjm; simp [N, Matrix.one_apply, Pi.single_apply]
        · simp [N, Matrix.one_apply, hjm, Pi.single_apply, Ne.symm hjm]
      simp_rw [hl_eq]
      have hmul := congrFun (congrFun hinv i) m
      simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hmul
    rwa [heq] at hsum_mem
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : Alg) := by
    funext j
    simp [Pi.single_apply]
  rw [hv]
  exact L.sum_mem (fun i _ => L.smul_mem _ (hsingle i))

-- The 4-dimensional indecomposable periodic module Mod

structure Mod where
  u1 : ℚ
  u2 : ℚ
  w1 : ℚ
  w2 : ℚ

lemma Mod.ext {m n : Mod} (hu1 : m.u1 = n.u1) (hu2 : m.u2 = n.u2)
    (hw1 : m.w1 = n.w1) (hw2 : m.w2 = n.w2) : m = n := by cases m; cases n; congr

instance : Zero Mod := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add Mod := ⟨fun m n => ⟨m.u1 + n.u1, m.u2 + n.u2, m.w1 + n.w1, m.w2 + n.w2⟩⟩
instance : Neg Mod := ⟨fun m => ⟨-m.u1, -m.u2, -m.w1, -m.w2⟩⟩
instance : Sub Mod := ⟨fun m n => ⟨m.u1 - n.u1, m.u2 - n.u2, m.w1 - n.w1, m.w2 - n.w2⟩⟩

@[simp] lemma mod_zero_u1 : (0 : Mod).u1 = 0 := rfl
@[simp] lemma mod_zero_u2 : (0 : Mod).u2 = 0 := rfl
@[simp] lemma mod_zero_w1 : (0 : Mod).w1 = 0 := rfl
@[simp] lemma mod_zero_w2 : (0 : Mod).w2 = 0 := rfl
@[simp] lemma mod_add_u1 (m n : Mod) : (m + n).u1 = m.u1 + n.u1 := rfl
@[simp] lemma mod_add_u2 (m n : Mod) : (m + n).u2 = m.u2 + n.u2 := rfl
@[simp] lemma mod_add_w1 (m n : Mod) : (m + n).w1 = m.w1 + n.w1 := rfl
@[simp] lemma mod_add_w2 (m n : Mod) : (m + n).w2 = m.w2 + n.w2 := rfl
@[simp] lemma mod_neg_u1 (m : Mod) : (-m).u1 = -m.u1 := rfl
@[simp] lemma mod_neg_u2 (m : Mod) : (-m).u2 = -m.u2 := rfl
@[simp] lemma mod_neg_w1 (m : Mod) : (-m).w1 = -m.w1 := rfl
@[simp] lemma mod_neg_w2 (m : Mod) : (-m).w2 = -m.w2 := rfl
@[simp] lemma mod_sub_u1 (m n : Mod) : (m - n).u1 = m.u1 - n.u1 := rfl
@[simp] lemma mod_sub_u2 (m n : Mod) : (m - n).u2 = m.u2 - n.u2 := rfl
@[simp] lemma mod_sub_w1 (m n : Mod) : (m - n).w1 = m.w1 - n.w1 := rfl
@[simp] lemma mod_sub_w2 (m n : Mod) : (m - n).w2 = m.w2 - n.w2 := rfl

instance : AddCommGroup Mod where
  add_assoc _ _ _ := by apply Mod.ext <;> simp <;> ring
  zero_add _ := by apply Mod.ext <;> simp
  add_zero _ := by apply Mod.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := by apply Mod.ext <;> simp <;> ring
  neg_add_cancel _ := by apply Mod.ext <;> simp
  add_comm _ _ := by apply Mod.ext <;> simp <;> ring

instance : SMul Alg Mod := ⟨fun r m =>
  ⟨r.a * m.u1,
   r.a * m.u2,
   r.a * m.w1 + r.b * (2 * m.u1 + 2 * m.u2) + r.c * (-m.u1 + 2 * m.u2),
   r.a * m.w2 + r.b * (-m.u1 + 2 * m.u2) + r.c * (-m.u1 - m.u2)⟩⟩

@[simp] lemma mod_smul_u1 (r : Alg) (m : Mod) : (r • m).u1 = r.a * m.u1 := rfl
@[simp] lemma mod_smul_u2 (r : Alg) (m : Mod) : (r • m).u2 = r.a * m.u2 := rfl
@[simp] lemma mod_smul_w1 (r : Alg) (m : Mod) :
    (r • m).w1 = r.a * m.w1 + r.b * (2 * m.u1 + 2 * m.u2) + r.c * (-m.u1 + 2 * m.u2) := rfl
@[simp] lemma mod_smul_w2 (r : Alg) (m : Mod) :
    (r • m).w2 = r.a * m.w2 + r.b * (-m.u1 + 2 * m.u2) + r.c * (-m.u1 - m.u2) := rfl

instance : Module Alg Mod where
  one_smul _ := by apply Mod.ext <;> simp
  mul_smul _ _ _ := by apply Mod.ext <;> simp <;> ring
  smul_zero _ := by apply Mod.ext <;> simp
  smul_add _ _ _ := by apply Mod.ext <;> simp <;> ring
  add_smul _ _ _ := by apply Mod.ext <;> simp <;> ring
  zero_smul _ := by apply Mod.ext <;> simp

def modCover : (Fin 2 → Alg) →ₗ[Alg] Mod where
  toFun f := f 0 • ⟨1, 0, 0, 0⟩ + f 1 • ⟨0, 1, 0, 0⟩
  map_add' f g := by apply Mod.ext <;> simp <;> ring
  map_smul' r f := by apply Mod.ext <;> simp <;> ring

lemma modCover_surjective : Function.Surjective modCover := by
  intro m
  refine ⟨![⟨m.u1, (m.w1 - m.w2) / 3, (-m.w1 - 2 * m.w2) / 3, 0⟩, ⟨m.u2, 0, 0, 0⟩], ?_⟩
  apply Mod.ext <;> simp [modCover] <;> ring

instance : Module.Finite Alg Mod :=
  Module.Finite.of_surjective modCover modCover_surjective

lemma modCover_isProjectiveCover : IsProjectiveCover modCover := by
  refine ⟨inferInstance, modCover_surjective, ?_⟩
  apply isSuperfluous_of_subset_rad
  intro f hf i
  have h0 : modCover f = 0 := hf
  have hu1 : (modCover f).u1 = 0 := by rw [h0]; rfl
  have hu2 : (modCover f).u2 = 0 := by rw [h0]; rfl
  fin_cases i
  · simpa [modCover] using hu1
  · simpa [modCover] using hu2

def modKerEquiv : LinearMap.ker modCover ≃ₗ[Alg] Mod where
  toFun x :=
    ⟨((x.1 0).b + (x.1 0).c) / 3,
     ((x.1 0).c - 2 * (x.1 0).b) / 6,
     ((x.1 0).d + 2 * (x.1 1).d) / 3,
     ((x.1 1).d - (x.1 0).d) / 3⟩
  map_add' x y := by apply Mod.ext <;> simp <;> ring
  map_smul' r x := by
    have hx := x.2
    have h0 : modCover x.1 = 0 := hx
    have ha0 : (x.1 0).a = 0 := by
      have := congrArg Mod.u1 h0; simpa [modCover] using this
    have ha1 : (x.1 1).a = 0 := by
      have := congrArg Mod.u2 h0; simpa [modCover] using this
    have hw1 : 2 * (x.1 0).b - (x.1 0).c + 2 * (x.1 1).b + 2 * (x.1 1).c = 0 := by
      have := congrArg Mod.w1 h0; simp [modCover] at this; linarith
    have hw2 : -(x.1 0).b - (x.1 0).c + 2 * (x.1 1).b - (x.1 1).c = 0 := by
      have := congrArg Mod.w2 h0; simp [modCover] at this; linarith
    have hb1 : (x.1 1).b = (x.1 0).c / 2 := by linarith
    have hc1 : (x.1 1).c = -(x.1 0).b := by linarith
    apply Mod.ext <;> simp [ha0, ha1, hb1, hc1] <;> ring
  invFun m :=
    ⟨![⟨0, m.u1 - 2 * m.u2, 2 * m.u1 + 2 * m.u2, m.w1 - 2 * m.w2⟩,
       ⟨0, m.u1 + m.u2, -m.u1 + 2 * m.u2, m.w1 + m.w2⟩], by
      change modCover _ = 0
      apply Mod.ext <;> simp [modCover] <;> ring⟩
  left_inv x := by
    have hx := x.2
    have h0 : modCover x.1 = 0 := hx
    have ha0 : (x.1 0).a = 0 := by
      have := congrArg Mod.u1 h0; simpa [modCover] using this
    have ha1 : (x.1 1).a = 0 := by
      have := congrArg Mod.u2 h0; simpa [modCover] using this
    have hw1 : 2 * (x.1 0).b - (x.1 0).c + 2 * (x.1 1).b + 2 * (x.1 1).c = 0 := by
      have := congrArg Mod.w1 h0; simp [modCover] at this; linarith
    have hw2 : -(x.1 0).b - (x.1 0).c + 2 * (x.1 1).b - (x.1 1).c = 0 := by
      have := congrArg Mod.w2 h0; simp [modCover] at this; linarith
    apply Subtype.ext
    funext i
    fin_cases i <;> apply Alg.ext <;> simp [ha0, ha1] <;> linarith
  right_inv m := by apply Mod.ext <;> simp <;> ring

lemma isPeriodic_mod : IsPeriodic Alg (ModuleCat.of Alg Mod) := by
  apply Relation.TransGen.single
  exact ⟨ModuleCat.of Alg (Fin 2 → Alg), modCover, modCover_isProjectiveCover, ⟨modKerEquiv⟩⟩

lemma isIndecomposable_mod : IsIndecomposable Alg Mod := by
  refine ⟨⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, fun h => by
      have := congrArg Mod.u1 h; norm_num at this⟩, ?_⟩
  have hsoc : ∀ (L : Submodule Alg Mod) (m : Mod), m ∈ L → (m.u1 ≠ 0 ∨ m.u2 ≠ 0) →
      ∀ w1 w2 : ℚ, (⟨0, 0, w1, w2⟩ : Mod) ∈ L := by
    intro L m hm hne w1 w2
    set D : ℚ := -3 * (m.u1 ^ 2 + 2 * m.u2 ^ 2)
    have hD : D ≠ 0 := by
      rcases hne with h1 | h2
      · have := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg m.u2]
      · have := sq_pos_of_ne_zero h2; nlinarith [sq_nonneg m.u1]
    set b : ℚ := (w1 * (-m.u1 - m.u2) - w2 * (-m.u1 + 2 * m.u2)) / D
    set c : ℚ := ((2 * m.u1 + 2 * m.u2) * w2 - (-m.u1 + 2 * m.u2) * w1) / D
    have hmem : (⟨0, b, c, 0⟩ : Alg) • m ∈ L := L.smul_mem _ hm
    have heq : (⟨0, b, c, 0⟩ : Alg) • m = ⟨0, 0, w1, w2⟩ := by
      apply Mod.ext
      · simp
      · simp
      · simp only [mod_smul_w1, zero_mul, zero_add, b, c]; field_simp [hD]; simp only [D]; ring
      · simp only [mod_smul_w2, zero_mul, zero_add, b, c]; field_simp [hD]; simp only [D]; ring
    rwa [heq] at hmem
  intro L₁ L₂ hcompl
  by_cases h1 : ∃ m ∈ L₁, m.u1 ≠ 0 ∨ m.u2 ≠ 0
  · right
    rcases h1 with ⟨m, hm, hne⟩
    have hsoc1 := hsoc L₁ m hm hne
    rw [eq_bot_iff]
    intro n hn
    have hnu : n.u1 = 0 ∧ n.u2 = 0 := by
      by_contra h
      have hne2 : n.u1 ≠ 0 ∨ n.u2 ≠ 0 := by tauto
      have hsoc2 := hsoc L₂ n hn hne2
      have hbot : (⟨0, 0, 1, 0⟩ : Mod) ∈ L₁ ⊓ L₂ := ⟨hsoc1 1 0, hsoc2 1 0⟩
      rw [hcompl.inf_eq_bot] at hbot
      have : (⟨0, 0, 1, 0⟩ : Mod) = 0 := hbot
      have : (1 : ℚ) = 0 := congrArg Mod.w1 this
      norm_num at this
    have hn1 : n ∈ L₁ := by
      have : n = ⟨0, 0, n.w1, n.w2⟩ := by apply Mod.ext <;> simp [hnu.1, hnu.2]
      rw [this]; exact hsoc1 n.w1 n.w2
    have hbot : n ∈ L₁ ⊓ L₂ := ⟨hn1, hn⟩
    rw [hcompl.inf_eq_bot] at hbot
    exact hbot
  · left
    push_neg at h1
    have htop : (⟨1, 0, 0, 0⟩ : Mod) ∈ L₁ ⊔ L₂ := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨m₁, hm₁, m₂, hm₂, hsum⟩
    have hm1u := h1 m₁ hm₁
    have hm2u : m₂.u1 ≠ 0 ∨ m₂.u2 ≠ 0 := by
      left
      have := congrArg Mod.u1 hsum
      simp [hm1u.1] at this
      linarith
    have hsoc2 := hsoc L₂ m₂ hm₂ hm2u
    rw [eq_bot_iff]
    intro m hm
    have hmu := h1 m hm
    have hm2' : m ∈ L₂ := by
      have : m = ⟨0, 0, m.w1, m.w2⟩ := by apply Mod.ext <;> simp [hmu.1, hmu.2]
      rw [this]; exact hsoc2 m.w1 m.w2
    have hbot : m ∈ L₁ ⊓ L₂ := ⟨hm, hm2'⟩
    rw [hcompl.inf_eq_bot] at hbot
    exact hbot

-- Uniqueness of projective covers up to isomorphism

lemma ker_equiv_of_projectiveCover {P₁ P₂ X : Type}
    [AddCommGroup P₁] [Module Alg P₁]
    [AddCommGroup P₂] [Module Alg P₂]
    [AddCommGroup X] [Module Alg X]
    (π₁ : P₁ →ₗ[Alg] X) (π₂ : P₂ →ₗ[Alg] X)
    (h₁ : IsProjectiveCover π₁) (h₂ : IsProjectiveCover π₂) :
    Nonempty (LinearMap.ker π₁ ≃ₗ[Alg] LinearMap.ker π₂) := by
  haveI : Module.Projective Alg P₁ := h₁.1
  haveI : Module.Projective Alg P₂ := h₂.1
  obtain ⟨f, hf⟩ := Module.projective_lifting_property π₁ π₂ h₁.2.1
  have hf_surj : Function.Surjective f := by
    have hsup : LinearMap.ker π₁ ⊔ LinearMap.range f = ⊤ := by
      rw [eq_top_iff]
      intro p₁ _
      obtain ⟨p₂, hp₂⟩ := h₂.2.1 (π₁ p₁)
      have hker : p₁ - f p₂ ∈ LinearMap.ker π₁ := by
        simp [LinearMap.mem_ker, ← LinearMap.comp_apply, hf, hp₂]
      have hdecomp : p₁ = (p₁ - f p₂) + f p₂ := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup hker ⟨p₂, rfl⟩
    have hrange := h₁.2.2 (LinearMap.range f) hsup
    intro p₁
    have : p₁ ∈ LinearMap.range f := by rw [hrange]; trivial
    exact this
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf_surj
  have hker_le : LinearMap.ker f ≤ LinearMap.ker π₂ := by
    intro p₂ hp₂
    simp only [LinearMap.mem_ker] at hp₂ ⊢
    rw [← hf, LinearMap.comp_apply, hp₂, map_zero]
  have hsup2 : LinearMap.ker π₂ ⊔ LinearMap.range g = ⊤ := by
    rw [eq_top_iff]
    intro p₂ _
    have hker : p₂ - g (f p₂) ∈ LinearMap.ker f := by
      simp only [LinearMap.mem_ker, map_sub, sub_eq_zero]
      have hfg := LinearMap.congr_fun hg (f p₂)
      simpa [LinearMap.comp_apply] using hfg.symm
    have hdecomp : p₂ = (p₂ - g (f p₂)) + g (f p₂) := by abel
    rw [hdecomp]
    exact Submodule.add_mem_sup (hker_le hker) ⟨f p₂, rfl⟩
  have hrange_g : LinearMap.range g = ⊤ := h₂.2.2 (LinearMap.range g) hsup2
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro p₂ hp₂
    have : p₂ ∈ LinearMap.range g := by rw [hrange_g]; trivial
    rcases this with ⟨p₁, rfl⟩
    have hp1 : p₁ = 0 := by
      have h1 : f (g p₁) = 0 := hp₂
      rwa [← LinearMap.comp_apply, hg, LinearMap.id_apply] at h1
    simp [hp1]
  let eP : P₂ ≃ₗ[Alg] P₁ := LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨{
    toFun := fun x => ⟨eP.symm x.1, by
      simp only [LinearMap.mem_ker]
      rw [← hf, LinearMap.comp_apply]
      change π₁ (eP (eP.symm x.1)) = 0
      rw [eP.apply_symm_apply]
      exact x.2⟩
    map_add' := fun x y => by ext; simp
    map_smul' := fun r x => by ext; simp
    invFun := fun y => ⟨eP y.1, by
      simp only [LinearMap.mem_ker]
      change π₁ (f y.1) = 0
      rw [← LinearMap.comp_apply, hf]
      exact y.2⟩
    left_inv := fun x => Subtype.ext (eP.apply_symm_apply x.1)
    right_inv := fun y => Subtype.ext (eP.symm_apply_apply y.1) }⟩

lemma syzygy_equiv_ker {X X' Y P : Type}
    [AddCommGroup X] [Module Alg X]
    [AddCommGroup X'] [Module Alg X']
    [AddCommGroup Y] [Module Alg Y]
    [AddCommGroup P] [Module Alg P]
    (hsyz : IsSyzygy Alg (ModuleCat.of Alg X) (ModuleCat.of Alg Y))
    (eX : X ≃ₗ[Alg] X')
    (π : P →ₗ[Alg] X') (hπ : IsProjectiveCover π) :
    Nonempty (Y ≃ₗ[Alg] LinearMap.ker π) := by
  rcases hsyz with ⟨P', π', hπ', ⟨eY⟩⟩
  let π₂ : P' →ₗ[Alg] X' := eX.toLinearMap.comp π'
  have hker_eq : LinearMap.ker π₂ = LinearMap.ker π' := by
    ext p; simp [π₂]
  have hπ₂ : IsProjectiveCover π₂ := by
    refine ⟨hπ'.1, eX.surjective.comp hπ'.2.1, ?_⟩
    rw [hker_eq]
    exact hπ'.2.2
  obtain ⟨eK⟩ := ker_equiv_of_projectiveCover π₂ π hπ₂ hπ
  have eK' : LinearMap.ker π' ≃ₗ[Alg] LinearMap.ker π₂ :=
    LinearEquiv.ofEq _ _ hker_eq.symm
  exact ⟨eY.symm.trans (eK'.trans eK)⟩

-- Case 1: N = ⊤ (free of rank 1) is not periodic

lemma syzygy_of_subsingleton (X Y : ModuleCat.{0} Alg) [Subsingleton X]
    (h : IsSyzygy Alg X Y) : Subsingleton Y := by
  rcases h with ⟨P, π, hπ, ⟨e⟩⟩
  have hker : LinearMap.ker π = ⊤ := by
    rw [eq_top_iff]; intro p _; simp [Subsingleton.elim (π p) 0]
  have hbot : (⊥ : Submodule Alg P) = ⊤ := by
    apply hπ.2.2 ⊥
    rw [hker, top_sup_eq]
  haveI : Subsingleton P := by
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ (⊥ : Submodule Alg P) := by rw [hbot]; trivial
    have hy : y ∈ (⊥ : Submodule Alg P) := by rw [hbot]; trivial
    simp only [Submodule.mem_bot] at hx hy
    rw [hx, hy]
  exact e.symm.injective.subsingleton

lemma not_periodic_top : ¬ IsPeriodic Alg (ModuleCat.of Alg (⊤ : Submodule Alg Alg)) := by
  intro hper
  have hstep : ∀ Y : ModuleCat.{0} Alg,
      Relation.TransGen (IsSyzygy Alg) (ModuleCat.of Alg (⊤ : Submodule Alg Alg)) Y →
      Subsingleton Y := by
    intro Y h
    induction h with
    | single h1 =>
      have eTop : (⊤ : Submodule Alg Alg) ≃ₗ[Alg] Alg := Submodule.topEquiv
      have hid : IsProjectiveCover (LinearMap.id : Alg →ₗ[Alg] Alg) := by
        refine ⟨inferInstance, Function.surjective_id, ?_⟩
        intro L hL; simpa [LinearMap.ker_id] using hL
      obtain ⟨e⟩ := syzygy_equiv_ker h1 eTop LinearMap.id hid
      haveI : Subsingleton (LinearMap.ker (LinearMap.id : Alg →ₗ[Alg] Alg)) := by
        refine ⟨fun x y => ?_⟩
        apply Subtype.ext
        have hx : x.1 = 0 := x.2
        have hy : y.1 = 0 := y.2
        rw [hx, hy]
      exact e.injective.subsingleton
    | tail _ hstep ih =>
      exact @syzygy_of_subsingleton _ _ ih hstep
  haveI : Subsingleton (⊤ : Submodule Alg Alg) := hstep _ hper
  have hne : (⟨1, trivial⟩ : (⊤ : Submodule Alg Alg)) ≠ ⟨0, trivial⟩ := by
    intro h
    have : (1 : Alg) = 0 := congrArg Subtype.val h
    have : (1 : ℚ) = 0 := congrArg Alg.a this
    norm_num at this
  exact hne (Subsingleton.elim _ _)

-- Case 2: 2-dimensional submodules N_sub α β

def Nsub (α β : ℚ) : Submodule Alg Alg where
  carrier := {u | u.a = 0 ∧ ∃ t : ℚ, u.b = t * α ∧ u.c = t * β}
  zero_mem' := ⟨rfl, 0, by simp, by simp⟩
  add_mem' := by
    rintro u v ⟨hua, t₁, hb₁, hc₁⟩ ⟨hva, t₂, hb₂, hc₂⟩
    exact ⟨by simp [hua, hva], t₁ + t₂, by simp [hb₁, hb₂]; ring, by simp [hc₁, hc₂]; ring⟩
  smul_mem' := by
    rintro r u ⟨hua, t, hb, hc⟩
    exact ⟨by simp [hua], r.a * t, by simp [hua, hb]; ring, by simp [hua, hc]; ring⟩

def NsubCover (α β : ℚ) : Alg →ₗ[Alg] Nsub α β where
  toFun r := ⟨r * ⟨0, α, β, 0⟩, by
    refine ⟨by simp, r.a, by simp, by simp⟩⟩
  map_add' r s := by apply Subtype.ext; apply Alg.ext <;> simp <;> ring
  map_smul' r s := by apply Subtype.ext; apply Alg.ext <;> simp <;> ring

lemma NsubCover_isProjectiveCover (α β : ℚ) (hne : α ≠ 0 ∨ β ≠ 0) :
    IsProjectiveCover (NsubCover α β) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rintro ⟨u, hua, t, hub, huc⟩
    have hdet : (2 * α + β) ^ 2 + (-α + β) ^ 2 ≠ 0 := by
      rcases hne with hα | hβ
      · have := sq_pos_of_ne_zero hα
        nlinarith [sq_nonneg (2 * α + β), sq_nonneg (-α + β), sq_nonneg β]
      · have := sq_pos_of_ne_zero hβ
        nlinarith [sq_nonneg (2 * α + β), sq_nonneg (-α + β), sq_nonneg α]
    set D : ℚ := (2 * α + β) ^ 2 + (-α + β) ^ 2
    set b : ℚ := u.d * (2 * α + β) / D
    set c : ℚ := u.d * (-α + β) / D
    refine ⟨⟨t, b, c, 0⟩, ?_⟩
    apply Subtype.ext
    apply Alg.ext
    · simp [NsubCover, hua]
    · simp [NsubCover, hub]
    · simp [NsubCover, huc]
    · simp only [NsubCover, LinearMap.coe_mk, AddHom.coe_mk, mul_d, mul_zero, zero_mul, zero_add,
        add_zero, b, c]
      field_simp [hdet]
      simp only [D]
      ring
  · -- ker(NsubCover) consists of elements with a = 0, hence superfluous
    intro L hKL
    have h1 : (1 : Alg) ∈ LinearMap.ker (NsubCover α β) ⊔ L := by rw [hKL]; trivial
    rcases Submodule.mem_sup.mp h1 with ⟨k, hk, l, hl, hkl⟩
    have hka : k.a = 0 := by
      have h0 : (NsubCover α β k).1 = 0 := congrArg Subtype.val hk
      have hb : k.a * α = 0 := by have := congrArg Alg.b h0; simpa [NsubCover] using this
      have hc : k.a * β = 0 := by have := congrArg Alg.c h0; simpa [NsubCover] using this
      rcases hne with hα | hβ
      · exact (mul_eq_zero.mp hb).resolve_right hα
      · exact (mul_eq_zero.mp hc).resolve_right hβ
    have hl_eq : l = 1 - k := eq_sub_of_add_eq' hkl
    have hk3 : k * k * k = 0 := mul_rad_three k k k hka hka hka
    have hinv : (1 + k + k * k) * l = 1 := by
      rw [hl_eq]
      calc (1 + k + k * k) * (1 - k) = 1 - k * k * k := by noncomm_ring
        _ = 1 := by rw [hk3, sub_zero]
    have h1L : (1 : Alg) ∈ L := by
      rw [← hinv]
      exact L.smul_mem _ hl
    rw [eq_top_iff]
    intro r _
    simpa using L.smul_mem r h1L

lemma NsubCover_ker_equiv (α β : ℚ) (hne : α ≠ 0 ∨ β ≠ 0) :
    Nonempty (LinearMap.ker (NsubCover α β) ≃ₗ[Alg] Nsub (α - β) (2 * α + β)) := by
  have heq : LinearMap.ker (NsubCover α β) = Nsub (α - β) (2 * α + β) := by
    ext r
    constructor
    · intro hr
      have h0 : (NsubCover α β r).1 = 0 := congrArg Subtype.val hr
      have hb : r.a * α = 0 := by have := congrArg Alg.b h0; simpa [NsubCover] using this
      have hc : r.a * β = 0 := by have := congrArg Alg.c h0; simpa [NsubCover] using this
      have hd : 2 * r.b * α + r.b * β - r.c * α + r.c * β = 0 := by
        have := congrArg Alg.d h0; simpa [NsubCover] using this
      have ha : r.a = 0 := by
        rcases hne with hα | hβ
        · exact (mul_eq_zero.mp hb).resolve_right hα
        · exact (mul_eq_zero.mp hc).resolve_right hβ
      refine ⟨ha, ?_⟩
      by_cases h1 : α - β ≠ 0
      · refine ⟨r.b / (α - β), by field_simp, ?_⟩
        field_simp
        linarith
      · push_neg at h1
        have hαβ : α = β := sub_eq_zero.mp h1
        have hα0 : α ≠ 0 := by
          rcases hne with h | h
          · exact h
          · rwa [hαβ]
        have h3α : 2 * α + β ≠ 0 := by rw [← hαβ]; intro h; apply hα0; linarith
        refine ⟨r.c / (2 * α + β), ?_, by field_simp [h3α]⟩
        rw [hαβ] at hd ⊢
        simp only [sub_self, mul_zero]
        have h3 : 3 * r.b * β = 0 := by linarith
        have hβ0 : β ≠ 0 := by rwa [← hαβ]
        have hrb0 : r.b = 0 := by
          have : r.b * (3 * β) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right (fun h => hβ0 (by linarith))
        exact hrb0
    · rintro ⟨ha, t, hb, hc⟩
      change NsubCover α β r = 0
      apply Subtype.ext
      apply Alg.ext <;> simp [NsubCover, ha, hb, hc] <;> ring
  exact ⟨LinearEquiv.ofEq _ _ heq⟩

-- Matrix T^k recurrence and no-eigenvector theorem

def stepT (v : ℚ × ℚ) : ℚ × ℚ := (v.1 - v.2, 2 * v.1 + v.2)

def seqPQ : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => let (p, q) := seqPQ k; (p - 2 * q, p + q)

lemma seqPQ_mod3 : ∀ k : ℕ, 1 ≤ k →
    ((seqPQ k).1 % 3 = 1 ∧ (seqPQ k).2 % 3 = 1) ∨
    ((seqPQ k).1 % 3 = 2 ∧ (seqPQ k).2 % 3 = 2) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => left; decide
    | succ n =>
      have hrec : seqPQ (n + 2) =
          ((seqPQ (n + 1)).1 - 2 * (seqPQ (n + 1)).2, (seqPQ (n + 1)).1 + (seqPQ (n + 1)).2) := rfl
      rcases ih (by omega) with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · right; rw [hrec]; dsimp only; omega
      · left; rw [hrec]; dsimp only; omega

lemma seqPQ_q_ne_zero (k : ℕ) (hk : 1 ≤ k) : (seqPQ k).2 ≠ 0 := by
  rcases seqPQ_mod3 k hk with ⟨_, hq⟩ | ⟨_, hq⟩ <;> omega

lemma stepT_iterate (k : ℕ) (v : ℚ × ℚ) :
    stepT^[k] v =
      (((seqPQ k).1 : ℚ) * v.1 - ((seqPQ k).2 : ℚ) * v.2,
       2 * ((seqPQ k).2 : ℚ) * v.1 + ((seqPQ k).1 : ℚ) * v.2) := by
  induction k with
  | zero => simp [seqPQ]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [stepT, seqPQ, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ext <;> simp <;> ring

lemma stepT_iterate_ne_zero (k : ℕ) (v : ℚ × ℚ) (hv : v.1 ≠ 0 ∨ v.2 ≠ 0) :
    (stepT^[k] v).1 ≠ 0 ∨ (stepT^[k] v).2 ≠ 0 := by
  induction k with
  | zero => simpa using hv
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    by_contra h
    have h1 : (stepT (stepT^[m] v)).1 = 0 := by tauto
    have h2 : (stepT (stepT^[m] v)).2 = 0 := by tauto
    simp only [stepT] at h1 h2
    rcases ih with hα | hβ
    · exact hα (by linarith)
    · exact hβ (by linarith)

lemma stepT_no_eigen (k : ℕ) (hk : 1 ≤ k) (v : ℚ × ℚ) (hv : v.1 ≠ 0 ∨ v.2 ≠ 0) (r : ℚ) :
    ¬ ((stepT^[k] v).1 = r * v.1 ∧ (stepT^[k] v).2 = r * v.2) := by
  rintro ⟨h1, h2⟩
  rw [stepT_iterate] at h1 h2
  simp only at h1 h2
  have hq : ((seqPQ k).2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (seqPQ_q_ne_zero k hk)
  have hcomb : ((seqPQ k).2 : ℚ) * (2 * v.1 ^ 2 + v.2 ^ 2) = 0 := by
    linear_combination -v.2 * h1 + v.1 * h2
  have hsq : 2 * v.1 ^ 2 + v.2 ^ 2 = 0 := (mul_eq_zero.mp hcomb).resolve_left hq
  rcases hv with hα | hβ
  · have := sq_pos_of_ne_zero hα; nlinarith [sq_nonneg v.2]
  · have := sq_pos_of_ne_zero hβ; nlinarith [sq_nonneg v.1]

lemma Nsub_equiv_proportional {α₁ β₁ α₂ β₂ : ℚ}
    (h1 : α₁ ≠ 0 ∨ β₁ ≠ 0) (h2 : α₂ ≠ 0 ∨ β₂ ≠ 0)
    (e : Nsub α₁ β₁ ≃ₗ[Alg] Nsub α₂ β₂) :
    ∃ r : ℚ, α₁ = r * α₂ ∧ β₁ = r * β₂ := by
  let v₁ : Nsub α₁ β₁ := ⟨⟨0, α₁, β₁, 0⟩, ⟨rfl, 1, by simp, by simp⟩⟩
  let z₁ : Nsub α₁ β₁ := ⟨⟨0, 0, 0, 1⟩, ⟨rfl, 0, by simp, by simp⟩⟩
  have hzv : ∀ (x : Alg), x.a = 0 → x • z₁ = 0 := by
    intro x hxa; apply Subtype.ext; apply Alg.ext <;> simp [z₁, hxa]
  have hez_bc : (e z₁).1.b = 0 ∧ (e z₁).1.c = 0 := by
    have hx : (⟨0, 1, 0, 0⟩ : Alg) • e z₁ = 0 := by
      rw [← map_smul, hzv ⟨0, 1, 0, 0⟩ rfl, map_zero]
    have hy : (⟨0, 0, 1, 0⟩ : Alg) • e z₁ = 0 := by
      rw [← map_smul, hzv ⟨0, 0, 1, 0⟩ rfl, map_zero]
    have hxd : 2 * (e z₁).1.b + (e z₁).1.c = 0 := by
      have := congrArg (fun u : Nsub α₂ β₂ => u.1.d) hx; simpa using this
    have hyd : -(e z₁).1.b + (e z₁).1.c = 0 := by
      have := congrArg (fun u : Nsub α₂ β₂ => u.1.d) hy; simpa using this
    constructor <;> linarith
  have hez_d : (e z₁).1.d ≠ 0 := by
    intro hd
    have hez0 : e z₁ = 0 := by
      apply Subtype.ext; apply Alg.ext
      · exact (e z₁).2.1
      · exact hez_bc.1
      · exact hez_bc.2
      · exact hd
    have hz0 : z₁ = 0 := e.injective (by rwa [map_zero])
    have : (1 : ℚ) = 0 := congrArg (fun u : Nsub α₁ β₁ => u.1.d) hz0
    norm_num at this
  rcases (e v₁).2 with ⟨_, t, htb, htc⟩
  have hxv : (⟨0, 1, 0, 0⟩ : Alg) • v₁ = (⟨2 * α₁ + β₁, 0, 0, 0⟩ : Alg) • z₁ := by
    apply Subtype.ext; apply Alg.ext <;> simp [v₁, z₁] <;> ring
  have hyv : (⟨0, 0, 1, 0⟩ : Alg) • v₁ = (⟨-α₁ + β₁, 0, 0, 0⟩ : Alg) • z₁ := by
    apply Subtype.ext; apply Alg.ext <;> simp [v₁, z₁] <;> ring
  have hex : (⟨0, 1, 0, 0⟩ : Alg) • e v₁ = (⟨2 * α₁ + β₁, 0, 0, 0⟩ : Alg) • e z₁ := by
    rw [← map_smul, hxv, map_smul]
  have hey : (⟨0, 0, 1, 0⟩ : Alg) • e v₁ = (⟨-α₁ + β₁, 0, 0, 0⟩ : Alg) • e z₁ := by
    rw [← map_smul, hyv, map_smul]
  have eq1 : 2 * (t * α₂) + (t * β₂) = (2 * α₁ + β₁) * (e z₁).1.d := by
    have := congrArg (fun u : Nsub α₂ β₂ => u.1.d) hex
    simp [htb, htc] at this
    linarith
  have eq2 : -(t * α₂) + (t * β₂) = (-α₁ + β₁) * (e z₁).1.d := by
    have := congrArg (fun u : Nsub α₂ β₂ => u.1.d) hey
    simp [htb, htc] at this
    linarith
  refine ⟨t / (e z₁).1.d, ?_, ?_⟩
  · field_simp [hez_d]; linarith
  · field_simp [hez_d]; linarith

lemma not_periodic_Nsub (α β : ℚ) (hne : α ≠ 0 ∨ β ≠ 0) :
    ¬ IsPeriodic Alg (ModuleCat.of Alg (Nsub α β)) := by
  intro hper
  have htrack : ∀ Y : ModuleCat.{0} Alg,
      Relation.TransGen (IsSyzygy Alg) (ModuleCat.of Alg (Nsub α β)) Y →
      ∃ k : ℕ, 1 ≤ k ∧ Nonempty (Y ≃ₗ[Alg] Nsub (stepT^[k] (α, β)).1 (stepT^[k] (α, β)).2) := by
    intro Y h
    induction h with
    | single h1 =>
      obtain ⟨e1⟩ := syzygy_equiv_ker h1 (LinearEquiv.refl Alg _) (NsubCover α β)
        (NsubCover_isProjectiveCover α β hne)
      obtain ⟨e2⟩ := NsubCover_ker_equiv α β hne
      exact ⟨1, le_refl 1, ⟨e1.trans e2⟩⟩
    | tail _ hstep ih =>
      rcases ih with ⟨k, hk, ⟨eY⟩⟩
      have hne_k := stepT_iterate_ne_zero k (α, β) hne
      obtain ⟨e1⟩ := syzygy_equiv_ker hstep eY
        (NsubCover (stepT^[k] (α, β)).1 (stepT^[k] (α, β)).2)
        (NsubCover_isProjectiveCover _ _ hne_k)
      obtain ⟨e2⟩ := NsubCover_ker_equiv _ _ hne_k
      refine ⟨k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨e1.trans e2⟩
  rcases htrack _ hper with ⟨k, hk, ⟨e⟩⟩
  have hne_k := stepT_iterate_ne_zero k (α, β) hne
  obtain ⟨r, hr1, hr2⟩ := Nsub_equiv_proportional hne_k hne e.symm
  exact stepT_no_eigen k hk (α, β) hne r ⟨hr1, hr2⟩

-- Case 3: Dimension-growth invariant for S (dim 1) and J (dim 3)

def radSubmod (X : Type) [AddCommGroup X] [Module Alg X] : Submodule Alg X :=
  Submodule.span Alg {m : X | ∃ (r : Alg) (x : X), r.a = 0 ∧ m = r • x}

lemma smul_mem_radSubmod {X : Type} [AddCommGroup X] [Module Alg X]
    (r : Alg) (hr : r.a = 0) (x : X) : r • x ∈ radSubmod X :=
  Submodule.subset_span ⟨r, x, hr, rfl⟩

lemma radSubmod_smul_eq_zero {X : Type} [AddCommGroup X] [Module Alg X]
    (hz : ∀ x : X, (⟨0, 0, 0, 1⟩ : Alg) • x = 0)
    (r : Alg) (hr : r.a = 0) (m : X) (hm : m ∈ radSubmod X) : r • m = 0 := by
  refine Submodule.span_induction (p := fun y _ => r • y = 0) ?_ ?_ ?_ ?_ hm
  · rintro y ⟨s, x, hsa, rfl⟩
    rw [smul_smul]
    have hrs : r * s = (⟨(r * s).d, 0, 0, 0⟩ : Alg) * ⟨0, 0, 0, 1⟩ := by
      apply Alg.ext <;> simp [hr, hsa]
    rw [hrs, mul_smul, hz x, smul_zero]
  · simp
  · intro x y _ _ hx hy; rw [smul_add, hx, hy, add_zero]
  · intro a x _ hx
    have hcomm : r * a = (⟨a.a, 0, 0, 0⟩ : Alg) * r + (⟨(r * a - ⟨a.a, 0, 0, 0⟩ * r).d, 0, 0, 0⟩ : Alg) * ⟨0, 0, 0, 1⟩ := by
      apply Alg.ext <;> simp [hr] <;> ring
    rw [smul_smul, hcomm, add_smul, mul_smul, hx, smul_zero, zero_add, mul_smul, hz x, smul_zero]

def GoodGrow (X : ModuleCat.{0} Alg) : Prop :=
  letI : Module ℚ X := Module.compHom X (algebraMap ℚ Alg)
  Module.Finite ℚ X ∧
  (∀ x : X, (⟨0, 0, 0, 1⟩ : Alg) • x = 0) ∧
  Module.finrank ℚ ((radSubmod X).restrictScalars ℚ) <
    Module.finrank ℚ (X ⧸ (radSubmod X).restrictScalars ℚ)

lemma goodGrow_syzygy {X Y : ModuleCat.{0} Alg} (hX : GoodGrow X) (hsyz : IsSyzygy Alg X Y) :
    GoodGrow Y ∧
    @Module.finrank ℚ X _ _ (Module.compHom X (algebraMap ℚ Alg)) <
      @Module.finrank ℚ Y _ _ (Module.compHom Y (algebraMap ℚ Alg)) := by
  letI : Module ℚ X := Module.compHom X (algebraMap ℚ Alg)
  letI : Module ℚ Y := Module.compHom Y (algebraMap ℚ Alg)
  haveI : IsScalarTower ℚ Alg X :=
    ⟨fun q r x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  haveI : IsScalarTower ℚ Alg Y :=
    ⟨fun q r y => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  rcases hX with ⟨hfinX, hzX, hltX⟩
  haveI : Module.Finite ℚ X := hfinX
  let R := (radSubmod X).restrictScalars ℚ
  set t := Module.finrank ℚ (X ⧸ R)
  set s := Module.finrank ℚ R
  let b : Module.Basis (Fin t) ℚ (X ⧸ R) := Module.finBasis ℚ (X ⧸ R)
  have hlift : ∀ i : Fin t, ∃ e : X, R.mkQ e = b i :=
    fun i => Submodule.Quotient.mk_surjective R (b i)
  choose e he using hlift
  let π : (Fin t → Alg) →ₗ[Alg] X :=
    { toFun := fun f => ∑ i : Fin t, f i • e i
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by simp [Finset.smul_sum, smul_smul] }
  have hspan_top : ∀ x : X, ∃ c : Fin t → ℚ, x - ∑ i : Fin t, (algebraMap ℚ Alg (c i)) • e i ∈ radSubmod X := by
    intro x
    let c : Fin t → ℚ := fun i => b.repr (R.mkQ x) i
    refine ⟨c, ?_⟩
    have hq : R.mkQ (x - ∑ i : Fin t, (algebraMap ℚ Alg (c i)) • e i) = 0 := by
      rw [map_sub, map_sum]
      have hterm : ∀ i : Fin t,
          R.mkQ ((algebraMap ℚ Alg (c i)) • e i) = c i • b i := by
        intro i
        change R.mkQ (c i • e i) = c i • b i
        rw [map_smul, he i]
      simp_rw [hterm]
      rw [show (∑ i : Fin t, c i • b i) = R.mkQ x from b.sum_repr _]
      simp
    exact (Submodule.Quotient.mk_eq_zero R).mp hq
  have hπ_surj : Function.Surjective π := by
    have hrad_le : radSubmod X ≤ LinearMap.range π := by
      rw [radSubmod, Submodule.span_le]
      rintro y ⟨r, x, hra, rfl⟩
      rcases hspan_top x with ⟨c, hc⟩
      have hkill : r • (x - ∑ i : Fin t, (algebraMap ℚ Alg (c i)) • e i) = 0 :=
        radSubmod_smul_eq_zero hzX r hra _ hc
      rw [smul_sub, sub_eq_zero] at hkill
      refine ⟨fun i => r * algebraMap ℚ Alg (c i), ?_⟩
      change ∑ i, (r * algebraMap ℚ Alg (c i)) • e i = r • x
      rw [hkill, Finset.smul_sum]
      congr 1; ext i; rw [mul_smul]
    intro x
    rcases hspan_top x with ⟨c, hc⟩
    rcases hrad_le hc with ⟨f, hf⟩
    refine ⟨f + fun i => algebraMap ℚ Alg (c i), ?_⟩
    rw [map_add, hf]
    change (x - ∑ i, algebraMap ℚ Alg (c i) • e i) + ∑ i, algebraMap ℚ Alg (c i) • e i = x
    abel
  have hker_rad : ∀ f ∈ LinearMap.ker π, ∀ i : Fin t, (f i).a = 0 := by
    intro f hf
    have hsum0 : ∑ i : Fin t, f i • e i = 0 := hf
    have hq : R.mkQ (∑ i : Fin t, f i • e i) = 0 := by
      rw [hsum0, map_zero]
    rw [map_sum] at hq
    have hterm : ∀ i : Fin t, R.mkQ (f i • e i) = (f i).a • b i := by
      intro i
      have hdecomp : f i = algebraMap ℚ Alg (f i).a + ⟨0, (f i).b, (f i).c, (f i).d⟩ := by
        apply Alg.ext <;> simp
      conv_lhs => rw [hdecomp, add_smul, map_add]
      have hmem : (⟨0, (f i).b, (f i).c, (f i).d⟩ : Alg) • e i ∈ R :=
        smul_mem_radSubmod _ rfl (e i)
      have hmk0 : R.mkQ ((⟨0, (f i).b, (f i).c, (f i).d⟩ : Alg) • e i) = 0 :=
        (Submodule.Quotient.mk_eq_zero R).mpr hmem
      rw [hmk0, add_zero]
      change R.mkQ ((f i).a • e i) = (f i).a • b i
      rw [map_smul, he i]
    simp_rw [hterm] at hq
    intro i
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => (f j).a) hq i
  have hπ_cov : IsProjectiveCover π :=
    ⟨inferInstance, hπ_surj, isSuperfluous_of_subset_rad (LinearMap.ker π) hker_rad⟩
  obtain ⟨eY⟩ := syzygy_equiv_ker hsyz (LinearEquiv.refl Alg X) π hπ_cov
  let K := LinearMap.ker π
  haveI : Module.Finite ℚ K :=
    show Module.Finite ℚ (K.restrictScalars ℚ) from inferInstance
  have hzK : ∀ x : K, (⟨0, 0, 0, 1⟩ : Alg) • x = 0 := by
    intro x
    apply Subtype.ext
    funext i
    have ha : (x.1 i).a = 0 := hker_rad x.1 x.2 i
    apply Alg.ext <;> simp [ha]
  have hrankX : t + s = Module.finrank ℚ X := Submodule.finrank_quotient_add_finrank R
  have hrankDom : Module.finrank ℚ (Fin t → Alg) = 4 * t := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, finrank_alg, mul_comm]
  have hrankK : Module.finrank ℚ X + Module.finrank ℚ K = 4 * t := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (π.restrictScalars ℚ)
    have hrange : LinearMap.range (π.restrictScalars ℚ) = ⊤ := by
      rw [LinearMap.range_eq_top]; exact hπ_surj
    rw [hrange, finrank_top, hrankDom] at h1
    exact h1
  have hradK_le : Module.finrank ℚ ((radSubmod K).restrictScalars ℚ) ≤ t := by
    let φ : (radSubmod K).restrictScalars ℚ →ₗ[ℚ] (Fin t → ℚ) :=
      { toFun := fun x i => (x.1.1 i).d
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      have hd_eq : ∀ i, (x.1.1 i).d = (y.1.1 i).d := fun i => congrFun hxy i
      have habc0 : ∀ z ∈ radSubmod K, ∀ i, (z.1 i).a = 0 ∧ (z.1 i).b = 0 ∧ (z.1 i).c = 0 := by
        intro z hz
        refine Submodule.span_induction
          (p := fun w _ => ∀ i, (w.1 i).a = 0 ∧ (w.1 i).b = 0 ∧ (w.1 i).c = 0) ?_ ?_ ?_ ?_ hz
        · rintro w ⟨r, v, hra, rfl⟩ i
          have hva : (v.1 i).a = 0 := hker_rad v.1 v.2 i
          exact ⟨by simp [hra], by simp [hra, hva], by simp [hra, hva]⟩
        · intro i; exact ⟨rfl, rfl, rfl⟩
        · intro u v _ _ hu hv i
          exact ⟨by simp [(hu i).1, (hv i).1], by simp [(hu i).2.1, (hv i).2.1],
            by simp [(hu i).2.2, (hv i).2.2]⟩
        · intro r u _ hu i
          exact ⟨by simp [(hu i).1], by simp [(hu i).1, (hu i).2.1],
            by simp [(hu i).1, (hu i).2.2]⟩
      have hx0 := habc0 x.1 x.2
      have hy0 := habc0 y.1 y.2
      apply Subtype.ext; apply Subtype.ext; funext i
      apply Alg.ext
      · rw [(hx0 i).1, (hy0 i).1]
      · rw [(hx0 i).2.1, (hy0 i).2.1]
      · rw [(hx0 i).2.2, (hy0 i).2.2]
      · exact hd_eq i
    calc Module.finrank ℚ ((radSubmod K).restrictScalars ℚ)
        ≤ Module.finrank ℚ (Fin t → ℚ) := LinearMap.finrank_le_finrank_of_injective hφ_inj
      _ = t := Module.finrank_fin_fun ℚ
  have hrankK_split :
      Module.finrank ℚ (K ⧸ (radSubmod K).restrictScalars ℚ) +
        Module.finrank ℚ ((radSubmod K).restrictScalars ℚ) = Module.finrank ℚ K :=
    Submodule.finrank_quotient_add_finrank ((radSubmod K).restrictScalars ℚ)
  -- Transfer from K to Y via eY : Y ≃ₗ[Alg] K
  let eYq : Y ≃ₗ[ℚ] K := eY.restrictScalars ℚ
  have hfinY : Module.Finite ℚ Y := Module.Finite.equiv eYq.symm
  have hzY : ∀ y : Y, (⟨0, 0, 0, 1⟩ : Alg) • y = 0 := by
    intro y
    apply eY.injective
    rw [map_smul, map_zero, hzK]
  have hrad_map : Submodule.map eY.toLinearMap (radSubmod Y) = radSubmod K := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, radSubmod, Submodule.span_le]
      rintro y ⟨r, x, hra, rfl⟩
      show eY (r • x) ∈ radSubmod K
      rw [map_smul]
      exact smul_mem_radSubmod r hra (eY x)
    · rw [radSubmod, Submodule.span_le]
      rintro k ⟨r, w, hra, rfl⟩
      refine ⟨r • eY.symm w, smul_mem_radSubmod r hra (eY.symm w), ?_⟩
      change eY (r • eY.symm w) = r • w
      rw [map_smul, eY.apply_symm_apply]
  let eRad : (radSubmod Y).restrictScalars ℚ ≃ₗ[ℚ] (radSubmod K).restrictScalars ℚ :=
    { toFun := fun y => ⟨eY y.1, by
        rw [← hrad_map]; exact ⟨y.1, y.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add eY x.1 y.1)
      map_smul' := fun q x => Subtype.ext (eYq.map_smul q x.1)
      invFun := fun k => ⟨eY.symm k.1, by
        have hk : k.1 ∈ Submodule.map eY.toLinearMap (radSubmod Y) := by rw [hrad_map]; exact k.2
        rcases hk with ⟨y, hy, hyk⟩
        have : eY.symm k.1 = y := by rw [← hyk]; exact eY.symm_apply_apply y
        rwa [this]⟩
      left_inv := fun y => Subtype.ext (eY.symm_apply_apply y.1)
      right_inv := fun k => Subtype.ext (eY.apply_symm_apply k.1) }
  have hfrY : Module.finrank ℚ Y = Module.finrank ℚ K := LinearEquiv.finrank_eq eYq
  have hfrRadY : Module.finrank ℚ ((radSubmod Y).restrictScalars ℚ) =
      Module.finrank ℚ ((radSubmod K).restrictScalars ℚ) := LinearEquiv.finrank_eq eRad
  have hrankY_split :
      Module.finrank ℚ (Y ⧸ (radSubmod Y).restrictScalars ℚ) +
        Module.finrank ℚ ((radSubmod Y).restrictScalars ℚ) = Module.finrank ℚ Y :=
    Submodule.finrank_quotient_add_finrank ((radSubmod Y).restrictScalars ℚ)
  refine ⟨⟨hfinY, hzY, ?_⟩, ?_⟩
  · omega
  · omega

lemma not_periodic_of_goodGrow (X : ModuleCat.{0} Alg) (hX : GoodGrow X) :
    ¬ IsPeriodic Alg X := by
  intro hper
  have hgrow : ∀ Y : ModuleCat.{0} Alg, Relation.TransGen (IsSyzygy Alg) X Y →
      GoodGrow Y ∧
      @Module.finrank ℚ X _ _ (Module.compHom X (algebraMap ℚ Alg)) <
        @Module.finrank ℚ Y _ _ (Module.compHom Y (algebraMap ℚ Alg)) := by
    intro Y h
    induction h with
    | single h1 => exact goodGrow_syzygy hX h1
    | tail _ hstep ih =>
      have h2 := goodGrow_syzygy ih.1 hstep
      exact ⟨h2.1, lt_trans ih.2 h2.2⟩
  exact lt_irrefl _ (hgrow X hper).2

-- Classification of all nontrivial submodules of Alg

def radIdeal : Submodule Alg Alg where
  carrier := {u | u.a = 0}
  zero_mem' := rfl
  add_mem' := fun {u v} hu hv => by change u.a = 0 at hu; change v.a = 0 at hv; change (u + v).a = 0; simp [hu, hv]
  smul_mem' := fun r {u} hu => by change u.a = 0 at hu; change (r * u).a = 0; simp [hu]

def socIdeal : Submodule Alg Alg where
  carrier := {u | u.a = 0 ∧ u.b = 0 ∧ u.c = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' := fun {u v} hu hv => ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1], by simp [hu.2.2, hv.2.2]⟩
  smul_mem' := fun r {u} hu => ⟨by simp [hu.1], by simp [hu.1, hu.2.1], by simp [hu.1, hu.2.2]⟩

lemma goodGrow_soc : GoodGrow (ModuleCat.of Alg socIdeal) := by
  letI : Module ℚ socIdeal := Module.compHom socIdeal (algebraMap ℚ Alg)
  let e : socIdeal ≃ₗ[ℚ] ℚ :=
    { toFun := fun u => u.1.d
      map_add' := fun _ _ => rfl
      map_smul' := fun q u => by change (algebraMap ℚ Alg q * u.1).d = q * u.1.d; simp
      invFun := fun q => ⟨⟨0, 0, 0, q⟩, rfl, rfl, rfl⟩
      left_inv := fun u => by apply Subtype.ext; apply Alg.ext <;> simp [u.2.1, u.2.2.1, u.2.2.2]
      right_inv := fun _ => rfl }
  haveI : Module.Finite ℚ socIdeal := Module.Finite.equiv e.symm
  have hrad0 : radSubmod socIdeal = ⊥ := by
    rw [eq_bot_iff, radSubmod, Submodule.span_le]
    rintro y ⟨r, x, hra, rfl⟩
    show r • x = 0
    apply Subtype.ext; apply Alg.ext <;> simp [hra, x.2.1, x.2.2.1, x.2.2.2]
  have hfr0 : Module.finrank ℚ ((radSubmod socIdeal).restrictScalars ℚ) = 0 := by
    have : (radSubmod socIdeal).restrictScalars ℚ = ⊥ := by
      ext x; simp [hrad0]
    rw [this]; exact finrank_bot ℚ socIdeal
  have hfrS : Module.finrank ℚ socIdeal = 1 := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_self]
  have hsplit := Submodule.finrank_quotient_add_finrank ((radSubmod socIdeal).restrictScalars ℚ)
  refine ⟨inferInstance, ?_, ?_⟩
  · intro x; apply Subtype.ext; apply Alg.ext <;> simp [x.2.1, x.2.2.1, x.2.2.2]
  · change Module.finrank ℚ ((radSubmod socIdeal).restrictScalars ℚ) <
      Module.finrank ℚ (socIdeal ⧸ (radSubmod socIdeal).restrictScalars ℚ)
    omega

lemma goodGrow_rad : GoodGrow (ModuleCat.of Alg radIdeal) := by
  letI : Module ℚ radIdeal := Module.compHom radIdeal (algebraMap ℚ Alg)
  let e : radIdeal ≃ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun u => ![u.1.b, u.1.c, u.1.d]
      map_add' := fun u v => by funext i; fin_cases i <;> simp
      map_smul' := fun q u => by
        funext i; fin_cases i
        · change (algebraMap ℚ Alg q * u.1).b = q * u.1.b; simp
        · change (algebraMap ℚ Alg q * u.1).c = q * u.1.c; simp
        · change (algebraMap ℚ Alg q * u.1).d = q * u.1.d; simp
      invFun := fun f => ⟨⟨0, f 0, f 1, f 2⟩, rfl⟩
      left_inv := fun u => by
        have hua : u.1.a = 0 := u.2
        apply Subtype.ext; apply Alg.ext <;> simp [hua]
      right_inv := fun f => by funext i; fin_cases i <;> simp }
  haveI : Module.Finite ℚ radIdeal := Module.Finite.equiv e.symm
  have hfrR : Module.finrank ℚ radIdeal = 3 := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
  have hrad_le : Module.finrank ℚ ((radSubmod radIdeal).restrictScalars ℚ) ≤ 1 := by
    let φ : (radSubmod radIdeal).restrictScalars ℚ →ₗ[ℚ] ℚ :=
      { toFun := fun u => u.1.1.d
        map_add' := fun _ _ => rfl
        map_smul' := fun q u => by change (algebraMap ℚ Alg q * u.1.1).d = q * u.1.1.d; simp }
    have hφ_inj : Function.Injective φ := by
      intro u v huv
      have hd_eq : u.1.1.d = v.1.1.d := huv
      have hbc0 : ∀ y ∈ radSubmod radIdeal, y.1.b = 0 ∧ y.1.c = 0 := by
        intro y hy
        refine Submodule.span_induction (p := fun z _ => z.1.b = 0 ∧ z.1.c = 0) ?_ ?_ ?_ ?_ hy
        · rintro z ⟨r, x, hra, rfl⟩
          have hxa : x.1.a = 0 := x.2
          exact ⟨by simp [hra, hxa], by simp [hra, hxa]⟩
        · exact ⟨rfl, rfl⟩
        · intro x y _ _ hx hy; exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
        · intro r x _ hx
          have hxa : x.1.a = 0 := x.2
          exact ⟨by simp [hxa, hx.1], by simp [hxa, hx.2]⟩
      have hu0 := hbc0 u.1 u.2
      have hv0 := hbc0 v.1 v.2
      apply Subtype.ext; apply Subtype.ext; apply Alg.ext
      · rw [u.1.2, v.1.2]
      · rw [hu0.1, hv0.1]
      · rw [hu0.2, hv0.2]
      · exact hd_eq
    calc Module.finrank ℚ ((radSubmod radIdeal).restrictScalars ℚ)
        ≤ Module.finrank ℚ ℚ := LinearMap.finrank_le_finrank_of_injective hφ_inj
      _ = 1 := Module.finrank_self ℚ
  have hsplit := Submodule.finrank_quotient_add_finrank ((radSubmod radIdeal).restrictScalars ℚ)
  refine ⟨inferInstance, ?_, ?_⟩
  · intro x; have hxa : x.1.a = 0 := x.2; apply Subtype.ext; apply Alg.ext <;> simp [hxa]
  · change Module.finrank ℚ ((radSubmod radIdeal).restrictScalars ℚ) <
      Module.finrank ℚ (radIdeal ⧸ (radSubmod radIdeal).restrictScalars ℚ)
    omega

lemma no_periodic_submodule (N : Submodule Alg Alg)
    (hind : IsIndecomposable Alg N) : ¬ IsPeriodic Alg (ModuleCat.of Alg N) := by
  by_cases htop : N = ⊤
  · subst htop; exact not_periodic_top
  · have ha0 : ∀ u ∈ N, u.a = 0 := by
      intro u hu
      by_contra hua
      let v : Alg := (u.a⁻¹) • u
      have hv : v ∈ N := by
        have : v = (⟨u.a⁻¹, 0, 0, 0⟩ : Alg) • u := by apply Alg.ext <;> simp [v]
        rw [this]; exact N.smul_mem _ hu
      let j : Alg := v - 1
      have hja : j.a = 0 := by simp [j, v, hua]
      have hj3 : j * j * j = 0 := mul_rad_three j j j hja hja hja
      have hinv : (1 - j + j * j) * v = 1 := by
        have hvj : v = 1 + j := by simp [j]
        rw [hvj]
        calc (1 - j + j * j) * (1 + j) = 1 + j * j * j := by noncomm_ring
          _ = 1 := by rw [hj3, add_zero]
      have h1N : (1 : Alg) ∈ N := by
        rw [← hinv]; exact N.smul_mem _ hv
      apply htop
      rw [eq_top_iff]
      intro r _; simpa using N.smul_mem r h1N
    have hzN : (⟨0, 0, 0, 1⟩ : Alg) ∈ N := by
      rcases hind.1 with ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩
      have hne : u - v ≠ 0 := fun h => huv (Subtype.ext (sub_eq_zero.mp h))
      set w := u - v
      have hw : w ∈ N := N.sub_mem hu hv
      have hwa : w.a = 0 := ha0 w hw
      by_cases hbc : w.b = 0 ∧ w.c = 0
      · have hwd : w.d ≠ 0 := by
          intro hd; apply hne; apply Alg.ext <;> simp [hwa, hbc.1, hbc.2, hd]
        have hmem : (⟨w.d⁻¹, 0, 0, 0⟩ : Alg) • w ∈ N := N.smul_mem _ hw
        have heq : (⟨w.d⁻¹, 0, 0, 0⟩ : Alg) • w = ⟨0, 0, 0, 1⟩ := by
          apply Alg.ext <;> simp [hwa, hbc.1, hbc.2, hwd]
        rwa [heq] at hmem
      · have hdet : (2 * w.b + w.c) ≠ 0 ∨ (-w.b + w.c) ≠ 0 := by
          by_contra h; push_neg at h
          apply hbc; constructor <;> linarith
        rcases hdet with hx | hy
        · have hmem : (⟨(2 * w.b + w.c)⁻¹, 0, 0, 0⟩ : Alg) • ((⟨0, 1, 0, 0⟩ : Alg) • w) ∈ N :=
            N.smul_mem _ (N.smul_mem _ hw)
          have heq : (⟨(2 * w.b + w.c)⁻¹, 0, 0, 0⟩ : Alg) • ((⟨0, 1, 0, 0⟩ : Alg) • w) =
              ⟨0, 0, 0, 1⟩ := by
            apply Alg.ext <;> simp [hwa]
            field_simp [hx]
          rwa [heq] at hmem
        · have hmem : (⟨(-w.b + w.c)⁻¹, 0, 0, 0⟩ : Alg) • ((⟨0, 0, 1, 0⟩ : Alg) • w) ∈ N :=
            N.smul_mem _ (N.smul_mem _ hw)
          have heq : (⟨(-w.b + w.c)⁻¹, 0, 0, 0⟩ : Alg) • ((⟨0, 0, 1, 0⟩ : Alg) • w) =
              ⟨0, 0, 0, 1⟩ := by
            apply Alg.ext <;> simp [hwa]
            field_simp [hy]
          rwa [heq] at hmem
    -- Now split on whether N has 0, 1, or 2 linearly independent (b, c)-projections
    by_cases h0 : ∀ u ∈ N, u.b = 0 ∧ u.c = 0
    · have hEq : N = socIdeal := by
        ext u; constructor
        · intro hu; exact ⟨ha0 u hu, (h0 u hu).1, (h0 u hu).2⟩
        · rintro ⟨hua, hub, huc⟩
          have : u = (⟨u.d, 0, 0, 0⟩ : Alg) • ⟨0, 0, 0, 1⟩ := by
            apply Alg.ext <;> simp [hua, hub, huc]
          rw [this]; exact N.smul_mem _ hzN
      subst hEq
      exact not_periodic_of_goodGrow _ goodGrow_soc
    · push_neg at h0
      rcases h0 with ⟨u₀, hu₀, hbc₀⟩
      have hne₀ : u₀.b ≠ 0 ∨ u₀.c ≠ 0 := by tauto
      by_cases h1 : ∀ u ∈ N, ∃ t : ℚ, u.b = t * u₀.b ∧ u.c = t * u₀.c
      · have hEq : N = Nsub u₀.b u₀.c := by
          ext u; constructor
          · intro hu; exact ⟨ha0 u hu, h1 u hu⟩
          · rintro ⟨hua, t, hub, huc⟩
            have : u = (⟨t, 0, 0, 0⟩ : Alg) • u₀ + (⟨u.d - t * u₀.d, 0, 0, 0⟩ : Alg) • ⟨0, 0, 0, 1⟩ := by
              apply Alg.ext <;> simp [hua, ha0 u₀ hu₀, hub, huc] <;> ring
            rw [this]; exact N.add_mem (N.smul_mem _ hu₀) (N.smul_mem _ hzN)
        subst hEq
        exact not_periodic_Nsub u₀.b u₀.c hne₀
      · push_neg at h1
        rcases h1 with ⟨u₁, hu₁, hnotprop⟩
        have hdet : u₀.b * u₁.c - u₀.c * u₁.b ≠ 0 := by
          intro hdet0
          rcases hne₀ with hb0 | hc0
          · apply hnotprop (u₁.b / u₀.b) (by field_simp [hb0])
            field_simp [hb0]; linarith
          · apply hnotprop (u₁.c / u₀.c) (by field_simp [hc0]; linarith)
            field_simp [hc0]
        have hEq : N = radIdeal := by
          ext u; constructor
          · intro hu; exact ha0 u hu
          · intro hua
            change u.a = 0 at hua
            set D := u₀.b * u₁.c - u₀.c * u₁.b
            set t₀ := (u.b * u₁.c - u.c * u₁.b) / D
            set t₁ := (u₀.b * u.c - u₀.c * u.b) / D
            have hdecomp : u = (⟨t₀, 0, 0, 0⟩ : Alg) • u₀ + (⟨t₁, 0, 0, 0⟩ : Alg) • u₁ +
                (⟨u.d - t₀ * u₀.d - t₁ * u₁.d, 0, 0, 0⟩ : Alg) • ⟨0, 0, 0, 1⟩ := by
              apply Alg.ext
              · simp [hua, ha0 u₀ hu₀, ha0 u₁ hu₁]
              · simp only [add_b, smul_eq_mul, mul_b, zero_mul, add_zero, mul_zero, t₀, t₁]
                field_simp [hdet]; simp only [D]; ring
              · simp only [add_c, smul_eq_mul, mul_c, zero_mul, add_zero, mul_zero, t₀, t₁]
                field_simp [hdet]; simp only [D]; ring
              · simp
            rw [hdecomp]
            exact N.add_mem (N.add_mem (N.smul_mem _ hu₀) (N.smul_mem _ hu₁)) (N.smul_mem _ hzN)
        subst hEq
        exact not_periodic_of_goodGrow _ goodGrow_rad

end Mo323371Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323371.main) := by
  intro h
  obtain ⟨N, hNind, hNper⟩ :=
    h ℚ Mo323371Disproof.Alg Mo323371Disproof.isFrobenius_alg
      ⟨ModuleCat.of Mo323371Disproof.Alg Mo323371Disproof.Mod,
        inferInstance, Mo323371Disproof.isIndecomposable_mod, Mo323371Disproof.isPeriodic_mod⟩
  exact Mo323371Disproof.no_periodic_submodule N hNind hNper
