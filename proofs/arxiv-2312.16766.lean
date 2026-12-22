import OMAStatements.S_arxiv_2312_16766

namespace OMA.S_arxiv_2312_16766.Disproof
open OMA.S_arxiv_2312_16766

abbrev BV (N : ℕ) := Fin (N+1) → Fin 2 → ℂ

def actF (N n : ℕ) (x : Mat) (v : BV N) : BV N :=
  fun k => if h : n ≤ k.val then Matrix.mulVec x (v ⟨k.val - n, by omega⟩) else 0

lemma actF_add_x (N n : ℕ) (x y : Mat) (v : BV N) :
    actF N n (x + y) v = actF N n x v + actF N n y v := by
  funext k; simp only [actF, Pi.add_apply]; split_ifs <;> simp [Matrix.add_mulVec]

lemma actF_smul_x (N n : ℕ) (c : ℂ) (x : Mat) (v : BV N) :
    actF N n (c • x) v = c • actF N n x v := by
  funext k; simp only [actF, Pi.smul_apply]; split_ifs <;> simp [Matrix.smul_mulVec]

def projL (N : ℕ) (i : ℤ) : Module.End ℂ (BV N) where
  toFun v := fun k => if ((k.val : ℤ) - N = i) then v k else 0
  map_add' v w := by funext k; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext k; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

def actL (N n : ℕ) : Sl →ₗ[ℂ] Module.End ℂ (BV N) where
  toFun x :=
    { toFun := fun v => actF N n x.val v
      map_add' := fun v w => by
        funext k; simp only [actF, Pi.add_apply]; split_ifs <;> simp [Matrix.mulVec_add]
      map_smul' := fun c v => by
        funext k; simp only [actF, Pi.smul_apply, RingHom.id_apply]; split_ifs <;>
          simp [Matrix.mulVec_smul] }
  map_add' x y := by
    apply LinearMap.ext; intro v
    show actF N n (x + y).val v = actF N n x.val v + actF N n y.val v
    rw [← actF_add_x]; rfl
  map_smul' c x := by
    apply LinearMap.ext; intro v
    show actF N n (c • x).val v = c • actF N n x.val v
    rw [← actF_smul_x]; rfl

lemma actL_apply (N n : ℕ) (x : Sl) (v : BV N) : actL N n x v = actF N n x.val v := rfl
lemma projL_apply (N : ℕ) (i : ℤ) (v : BV N) (k) :
    projL N i v k = if ((k.val : ℤ) - N = i) then v k else 0 := rfl

def B (N : ℕ) : Rep where
  V := BV N
  proj := projL N
  orthogonal i j v := by
    funext k
    simp only [projL_apply]
    by_cases h : i = j
    · subst h; simp only [if_true, projL_apply]; split_ifs <;> rfl
    · simp only [h, if_false, Pi.zero_apply]
      split_ifs <;> first | rfl | omega
  grading := by
    refine ⟨Finset.univ.image (fun k : Fin (N+1) => ((k.val : ℤ) - N)), ?_, ?_⟩
    · intro i hi
      apply LinearMap.ext; intro v; funext k
      simp only [projL_apply, LinearMap.zero_apply, Pi.zero_apply]
      rw [if_neg]
      intro h; exact hi (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h⟩)
    · intro v
      funext k
      simp only [projL_apply, Finset.sum_apply]
      rw [Finset.sum_ite_eq]
      rw [if_pos (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)]
  act := actL N
  shifts n x j v := by
    funext k
    simp only [projL_apply, actL_apply, actF]
    by_cases h : n ≤ k.val
    · simp only [h, dif_pos]
      have : ((k.val - n : ℕ) : ℤ) - N = j - n ↔ (k.val : ℤ) - N = j := by
        push_cast [h]; omega
      simp only [this]
      split_ifs <;> simp
    · simp [h]
  bracket m n x y v := by
    funext k
    simp only [actL_apply, actF, Pi.sub_apply, LieSubalgebra.coe_bracket, Ring.lie_def]
    by_cases h : m + n ≤ k.val
    · have h1 : m ≤ k.val := by omega
      have h2 : n ≤ k.val := by omega
      have h3 : n ≤ k.val - m := by omega
      have h4 : m ≤ k.val - n := by omega
      simp only [h, h1, h2, h3, h4, dif_pos]
      rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have e1 : (⟨k.val - m - n, by omega⟩ : Fin (N+1)) = ⟨k.val - (m+n), by omega⟩ :=
        Fin.ext (by simp; omega)
      have e2 : (⟨k.val - n - m, by omega⟩ : Fin (N+1)) = ⟨k.val - (m+n), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [e1, e2]
    · rw [dif_neg h]
      split_ifs with h1 h2 h3 h4 <;> first | omega | simp

def uL (N : ℕ) : BV 0 →ₗ[ℂ] BV N where
  toFun v := fun k => if k.val = N then v 0 else 0
  map_add' v w := by funext k; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext k; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

lemma uL_apply (N : ℕ) (v : BV 0) (k) : uL N v k = if k.val = N then v 0 else 0 := rfl

lemma uL_proj (N : ℕ) (i : ℤ) (v : BV 0) : uL N (projL 0 i v) = projL N i (uL N v) := by
  funext k
  simp only [uL_apply, projL_apply]
  by_cases hk : k.val = N
  · simp only [hk, if_true]
    have : ((N : ℕ) : ℤ) - N = (((0 : Fin (0+1)).val : ℕ) : ℤ) - ((0:ℕ):ℤ) := by simp
    rw [this]
  · simp only [hk, if_false]; split_ifs <;> rfl

lemma uL_act (N n : ℕ) (x : Mat) (v : BV 0) : uL N (actF 0 n x v) = actF N n x (uL N v) := by
  funext k
  simp only [uL_apply, actF]
  split_ifs <;> first | (exfalso; omega) | rfl | simp

def u (N : ℕ) : Hom (B 0) (B N) where
  map := uL N
  grade i v := uL_proj N i v
  equivariant n x v := uL_act N n x.val v

lemma u_inj (N : ℕ) : Function.Injective (u N).map := by
  intro v w h
  have h' : uL N v ⟨N, by omega⟩ = uL N w ⟨N, by omega⟩ := congrFun h _
  change (if (⟨N, by omega⟩ : Fin (N+1)).val = N then v 0 else 0) =
    (if (⟨N, by omega⟩ : Fin (N+1)).val = N then w 0 else 0) at h'
  rw [if_pos rfl, if_pos rfl] at h'
  funext j
  have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
  subst hj
  exact h'

def hx : Sl := ⟨!![1, 0; 0, -1], by
  simp [LieAlgebra.SpecialLinear.sl, Matrix.trace, Fin.sum_univ_two]⟩

lemma B_act (N n : ℕ) (x : Sl) (v : (B N).V) (k) : (B N).act n x v k = actF N n x.val v k := rfl
lemma u_map (N : ℕ) (v : (B 0).V) (k) : (u N).map v k = uL N v k := rfl

end OMA.S_arxiv_2312_16766.Disproof

open OMA.S_arxiv_2312_16766 OMA.S_arxiv_2312_16766.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_16766.main) := by
  rintro ⟨H⟩
  obtain ⟨I, f, hf, hI⟩ := H.enoughInjectives (B 0)
  obtain ⟨S, hS, -⟩ := I.grading
  set N := S.sup (fun s => s.natAbs) + 1 with hNdef
  have hN : (-(N:ℤ)) ∉ S := fun hm => by
    have := Finset.le_sup (f := fun s => s.natAbs) hm
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at this
    omega
  obtain ⟨g, hg⟩ := hI (B 0) (B N) (u N) f (u_inj N)
  let e' : (B 0).V := fun _ => Matrix.mulVec hx.val (Pi.single 0 1)
  let w : (B N).V := fun k => if k.val = 0 then Pi.single 0 1 else 0
  have h1 : (B N).act N hx w = (u N).map e' := by
    funext k
    rw [B_act, u_map]
    simp only [actF, uL_apply, e', w]
    by_cases hk : k.val = N
    · rw [dif_pos (by omega), if_pos hk, if_pos (by omega)]
    · rw [dif_neg (by omega), if_neg hk]
  have h2 : (B N).proj (-(N:ℤ)) w = w := by
    funext k
    show projL N _ w k = w k
    simp only [projL_apply, w]
    split_ifs <;> first | rfl | omega
  have h3 : g.map w = 0 := by
    rw [← h2, g.grade, hS _ hN]; rfl
  have h4 : f.map e' = 0 := by
    rw [← hg, ← h1, g.equivariant, h3, map_zero]
  have h5 : (e' : (B 0).V) = (0 : (B 0).V) := hf (by rw [h4, LinearMap.map_zero])
  have h6 : e' 0 0 = 0 := by
    have := congrArg (fun z : (B 0).V => (show BV 0 from z) 0 0) h5
    exact this
  simp [e', hx, Matrix.mulVec] at h6
