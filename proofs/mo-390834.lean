import OMAStatements.S_mo_390834

open OMA.S_mo_390834
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

namespace OMA.P_mo_390834

lemma j_sq (p q : ℕ) : OMA.S_mo_390834.J p q * OMA.S_mo_390834.J p q = 1 := by
  simp [OMA.S_mo_390834.J, fromBlocks_multiply, fromBlocks_one]

lemma j_star (p q : ℕ) : star (OMA.S_mo_390834.J p q) = OMA.S_mo_390834.J p q := by
  simp [OMA.S_mo_390834.J, star_eq_conjTranspose, fromBlocks_conjTranspose]

lemma k_subset (p q : ℕ) : KPQ p q ⊆ UPQ p q := by
  rintro g ⟨A,hA,D,hD,rfl⟩
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hA hD
  change (fromBlocks A 0 0 D)ᴴ * OMA.S_mo_390834.J p q * fromBlocks A 0 0 D = OMA.S_mo_390834.J p q
  simp [OMA.S_mo_390834.J, fromBlocks_conjTranspose, fromBlocks_multiply, hA, hD]

lemma k_iff (p q : ℕ) (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    g ∈ KPQ p q ↔ g ∈ UPQ p q ∧ g ∈ unitaryGroup (Fin p ⊕ Fin q) ℂ := by
  constructor
  · intro hg
    refine ⟨k_subset p q hg, ?_⟩
    rcases hg with ⟨A,hA,D,hD,rfl⟩
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hA hD ⊢
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, hA, hD]
  · rintro ⟨hg,hu⟩
    have hh : gᴴ * OMA.S_mo_390834.J p q * g = OMA.S_mo_390834.J p q := hg
    have hunit : g * gᴴ = 1 := mem_unitaryGroup_iff.mp hu
    have hc : OMA.S_mo_390834.J p q * g = g * OMA.S_mo_390834.J p q := by
      calc
        OMA.S_mo_390834.J p q * g = g * (gᴴ * OMA.S_mo_390834.J p q * g) := by simp [← mul_assoc, hunit]
        _ = _ := by rw [hh]
    rw [← fromBlocks_toBlocks g] at hc hu ⊢
    simp [OMA.S_mo_390834.J, fromBlocks_multiply] at hc
    have hB : g.toBlocks₁₂ = 0 := by
      have hb := hc.1
      ext i j
      have he := congrArg (fun M : Matrix (Fin p) (Fin q) ℂ => M i j) hb
      simp at he
      simp only [Matrix.zero_apply]
      linear_combination he / 2
    have hC : g.toBlocks₂₁ = 0 := by
      have hb := hc.2
      ext i j
      have he := congrArg (fun M : Matrix (Fin q) (Fin p) ℂ => M i j) hb
      simp at he
      simp only [Matrix.zero_apply]
      linear_combination -he / 2
    rw [hB,hC] at hu ⊢
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hu
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one] at hu
    exact ⟨_, mem_unitaryGroup_iff'.mpr hu.1, _, mem_unitaryGroup_iff'.mpr hu.2, rfl⟩

lemma k_compact (p q : ℕ) : IsCompact (KPQ p q) := by
  classical
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · have he : KPQ p q = {g | gᴴ * OMA.S_mo_390834.J p q * g = OMA.S_mo_390834.J p q} ∩ {g | gᴴ * g = 1} := by
      ext g
      exact (k_iff p q g).trans (by simp [UPQ, mem_unitaryGroup_iff', star_eq_conjTranspose])
    rw [he]
    exact (isClosed_eq (continuous_id.matrix_conjTranspose.mul continuous_const |>.mul continuous_id)
      continuous_const).inter (isClosed_eq (continuous_id.matrix_conjTranspose.mul continuous_id) continuous_const)
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, fun g hg => ?_⟩
    have hu := (k_iff p q g).mp hg |>.2
    have hv := mem_unitaryGroup_iff'.mp hu
    have hn := CStarRing.norm_star_mul_self (x := g)
    rw [hv] at hn
    have hself := CStarRing.norm_star_mul_self (x := (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ))
    simp only [star_one, one_mul] at hself
    have hone : ‖(1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)‖ ≤ 1 := by
      nlinarith [norm_nonneg (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)]
    nlinarith [norm_nonneg g]

lemma contraction {n : Type*} [Fintype n] [DecidableEq n]
    (S : Set (Matrix n n ℂ)) (hc : IsCompact S) (h1 : (1 : Matrix n n ℂ) ∈ S)
    (hm : ∀ {a b : Matrix n n ℂ}, a ∈ S → b ∈ S → a * b ∈ S)
    (hs : ∀ {a : Matrix n n ℂ}, a ∈ S → star a ∈ S)
    {g : Matrix n n ℂ} (hg : g ∈ S) : star g * g ≤ 1 := by
  let a := star g * g
  have ha : a ∈ S := hm (hs hg) hg
  have hadd : IsSelfAdjoint a := IsSelfAdjoint.star_mul_self g
  obtain ⟨C,hC⟩ := hc.isBounded.exists_norm_le
  have hp : ∀ k : ℕ, a ^ k ∈ S := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ]; exact hm ih ha
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg a (star_mul_self_nonneg g)).mp
  by_contra! h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C h
  have hbound := hC _ (hp (2 ^ k))
  rw [hadd.norm_pow_two_pow] at hbound
  have hpow := pow_right_mono₀ h.le ((Nat.lt_two_pow_self (n := k)).le)
  exact (not_lt_of_ge (hpow.trans hbound)) hk

lemma j_mem (p q : ℕ) : OMA.S_mo_390834.J p q ∈ KPQ p q := by
  exact ⟨1, by simp, -1, by rw [mem_unitaryGroup_iff']; simp, rfl⟩

lemma unit_inverse_star {p q : ℕ} (g : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ)
    (hg : (g : Matrix _ _ ℂ) ∈ UPQ p q) :
    star (g : Matrix _ _ ℂ) = OMA.S_mo_390834.J p q * (↑g⁻¹ : Matrix _ _ ℂ) * OMA.S_mo_390834.J p q := by
  have hh : star (g : Matrix _ _ ℂ) * OMA.S_mo_390834.J p q * (g : Matrix _ _ ℂ) = OMA.S_mo_390834.J p q := hg
  calc
    star (g : Matrix _ _ ℂ) = (star (g : Matrix _ _ ℂ) * OMA.S_mo_390834.J p q * (g : Matrix _ _ ℂ)) * ↑g⁻¹ * OMA.S_mo_390834.J p q := by
      simp [mul_assoc, j_sq]
    _ = _ := by rw [hh]

set_option maxHeartbeats 2000000 in
lemma maximal (p q : ℕ) (H : Subgroup (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ)
    (hk : KPQ p q ⊆ Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ))
    (hu : Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ) ⊆ UPQ p q)
    (hc : IsCompact (Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ))) :
    Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ) = KPQ p q := by
  let S := Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ)
  have h1 : (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) ∈ S := ⟨1,H.one_mem,rfl⟩
  have hm : ∀ {a b : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}, a ∈ S → b ∈ S → a*b ∈ S := by
    rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,H.mul_mem hx hy,rfl⟩
  have hs : ∀ {a : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}, a ∈ S → star a ∈ S := by
    rintro a ⟨x,hx,rfl⟩
    rw [unit_inverse_star x (hu ⟨x,hx,rfl⟩)]
    exact hm (hm (hk (j_mem p q)) ⟨x⁻¹,H.inv_mem hx,rfl⟩) (hk (j_mem p q))
  refine Set.Subset.antisymm ?_ hk
  rintro g ⟨x,hx,rfl⟩
  refine (k_iff p q _).mpr ⟨hu ⟨x,hx,rfl⟩, mem_unitaryGroup_iff'.mpr ?_⟩
  have hle := contraction S hc h1 hm hs (show (x : Matrix _ _ ℂ) ∈ S from ⟨x,hx,rfl⟩)
  have hinv := contraction S hc h1 hm hs (show (↑x⁻¹ : Matrix _ _ ℂ) ∈ S from ⟨x⁻¹,H.inv_mem hx,rfl⟩)
  refine le_antisymm hle ?_
  have hh := star_left_conjugate_le_conjugate hinv (x : Matrix _ _ ℂ)
  simpa [mul_assoc, ← star_mul] using hh

lemma upq_mul {p q : ℕ} {a b : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (ha : a ∈ UPQ p q) (hb : b ∈ UPQ p q) : a * b ∈ UPQ p q := by
  change star a * OMA.S_mo_390834.J p q * a = OMA.S_mo_390834.J p q at ha
  change star b * OMA.S_mo_390834.J p q * b = OMA.S_mo_390834.J p q at hb
  change star (a*b) * OMA.S_mo_390834.J p q * (a*b) = OMA.S_mo_390834.J p q
  calc
    star (a*b) * OMA.S_mo_390834.J p q * (a*b) = star b * (star a * OMA.S_mo_390834.J p q * a) * b := by simp [star_mul, mul_assoc]
    _ = _ := by rw [ha,hb]

set_option maxHeartbeats 2000000 in
lemma upq_units (p q : ℕ) :
    ∃ H : Subgroup (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ,
      Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ) = UPQ p q := by
  let H : Subgroup (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ :=
    { carrier := {g | (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) ∈ UPQ p q}
      one_mem' := by change (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ᴴ * OMA.S_mo_390834.J p q * 1 = OMA.S_mo_390834.J p q; simp
      mul_mem' := by
        intro a b ha hb
        change (a : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) ∈ UPQ p q at ha
        change (b : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) ∈ UPQ p q at hb
        change (a : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * (b : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) ∈ UPQ p q
        exact upq_mul ha hb
      inv_mem' := by
        intro g hg
        change star (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * OMA.S_mo_390834.J p q * (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = OMA.S_mo_390834.J p q at hg
        change star (↑g⁻¹ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * OMA.S_mo_390834.J p q * (↑g⁻¹ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = OMA.S_mo_390834.J p q
        have hv : (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * (↑g⁻¹ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = 1 := Units.mul_inv g
        have hvstar : star (↑g⁻¹ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * star (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = 1 := by
          rw [← star_mul, hv, star_one]
        calc
          _ = star (↑g⁻¹ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * (star (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * OMA.S_mo_390834.J p q * (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)) * (↑g⁻¹ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) := by rw [hg]
          _ = (star (↑g⁻¹ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * star (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)) * OMA.S_mo_390834.J p q * ((g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * (↑g⁻¹ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)) := by simp only [mul_assoc]
          _ = _ := by rw [hvstar,hv,one_mul,mul_one] }
  refine ⟨H, Set.Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hx) ?_⟩
  intro g hg
  have hh : star g * OMA.S_mo_390834.J p q * g = OMA.S_mo_390834.J p q := hg
  have hl : (OMA.S_mo_390834.J p q * star g * OMA.S_mo_390834.J p q) * g = 1 := by
    calc
      _ = OMA.S_mo_390834.J p q * (star g * OMA.S_mo_390834.J p q * g) := by simp only [mul_assoc]
      _ = 1 := by rw [hh,j_sq]
  let u : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ :=
    ⟨g, OMA.S_mo_390834.J p q * star g * OMA.S_mo_390834.J p q, mul_eq_one_comm.mp hl, hl⟩
  exact ⟨u,hg,rfl⟩

set_option maxHeartbeats 2000000 in
lemma boost (p q : ℕ) (i : Fin p) (j : Fin q) : ¬ UPQ p q ⊆ KPQ p q := by
  let A : Matrix (Fin p) (Fin p) ℂ := 1 + single i i (2/3)
  let D : Matrix (Fin q) (Fin q) ℂ := 1 + single j j (2/3)
  let B : Matrix (Fin p) (Fin q) ℂ := single i j (4/3)
  let C : Matrix (Fin q) (Fin p) ℂ := single j i (4/3)
  intro h
  have hg : fromBlocks A B C D ∈ UPQ p q := by
    change (fromBlocks A B C D)ᴴ * OMA.S_mo_390834.J p q * fromBlocks A B C D = OMA.S_mo_390834.J p q
    simp [A,B,C,D,OMA.S_mo_390834.J, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_add,
      conjTranspose_single, mul_add, add_mul, ← single_add, ← single_neg]
    refine ⟨?_,?_,?_,?_⟩
    all_goals try simp [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg]
    all_goals (apply Matrix.ext; intro a b)
    all_goals (simp [single_apply, Matrix.one_apply] <;> (try split_ifs) <;> (try simp_all) <;> norm_num <;> ring)
  obtain ⟨E,hE,F,hF,he⟩ := h hg
  have hb := (fromBlocks_inj.mp he).2.1
  have hz := congrArg (fun M : Matrix (Fin p) (Fin q) ℂ => M i j) hb
  norm_num [B] at hz

end OMA.P_mo_390834

open OMA.P_mo_390834

theorem OMA.solution : type_of% @OMA.S_mo_390834.main := by
  intro p q
  refine ⟨k_subset p q, k_compact p q, maximal p q, ?_⟩
  intro hp hq hc
  obtain ⟨H,hH⟩ := upq_units p q
  have hm := maximal p q H (hH.symm ▸ k_subset p q) hH.le (hH.symm ▸ hc)
  exact boost p q ⟨0,hp⟩ ⟨0,hq⟩ (hH.symm.trans hm).le
