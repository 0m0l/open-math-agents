import OMAStatements.S_mo_242795

namespace OMA.S_mo_242795

/-! ### Part 1: Non-abelian Moore complex fundamentals -/

private lemma mem_mooreSub_succ_iff (G : SimpGroup) (n : Nat) (x : G.obj (n + 1)) :
    x ∈ mooreSub G (n + 1) ↔ ∀ i : Fin (n + 1), G.face n i.succ x = 1 := by
  simp only [mooreSub, Subgroup.mem_iInf, MonoidHom.mem_ker]

private lemma mooreBoundaries_le_mooreSub (G : SimpGroup) (n : Nat) :
    mooreBoundaries G n ≤ mooreSub G n := by
  cases n with
  | zero =>
    intro x _
    trivial
  | succ m =>
    intro y hy
    rw [mooreBoundaries, Subgroup.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [mem_mooreSub_succ_iff] at hx ⊢
    intro i
    have hff := G.face_face m 0 ⟨i.val + 2, by omega⟩ (by simp) x
    have hidx1 : (⟨(0 : Fin (m + 3)).val, by simp⟩ : Fin (m + 2)) = 0 := Fin.ext rfl
    have hidx2 : (⟨(⟨i.val + 2, by omega⟩ : Fin (m + 3)).val - 1, by omega⟩ : Fin (m + 2)) =
        i.succ := by
      apply Fin.ext
      simp
    rw [hidx1, hidx2] at hff
    rw [← hff]
    have hx' : G.face (m + 1) ⟨i.val + 2, by omega⟩ x = 1 := by
      have hsucc : (⟨i.val + 2, by omega⟩ : Fin (m + 3)) =
          (⟨i.val + 1, by omega⟩ : Fin (m + 2)).succ := by
        apply Fin.ext
        simp
      rw [hsucc]
      exact hx ⟨i.val + 1, by omega⟩
    rw [hx', map_one]

private lemma mooreBoundaries_le_mooreCycles (G : SimpGroup) (n : Nat) :
    mooreBoundaries G n ≤ mooreCycles G n := by
  cases n with
  | zero =>
    intro x _
    trivial
  | succ m =>
    intro y hy
    refine Subgroup.mem_inf.mpr ⟨mooreBoundaries_le_mooreSub G (m + 1) hy, ?_⟩
    rw [mooreBoundaries, Subgroup.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [MonoidHom.mem_ker]
    have hff := G.face_face m 0 ⟨1, by omega⟩ (by simp) x
    have hidx1 : (⟨(0 : Fin (m + 3)).val, by simp⟩ : Fin (m + 2)) = 0 := Fin.ext rfl
    have hidx2 : (⟨(⟨1, by omega⟩ : Fin (m + 3)).val - 1, by omega⟩ : Fin (m + 2)) = 0 := by
      apply Fin.ext
      simp
    rw [hidx1, hidx2] at hff
    rw [← hff]
    rw [mem_mooreSub_succ_iff] at hx
    have h1 : (⟨1, by omega⟩ : Fin (m + 3)) = (0 : Fin (m + 2)).succ := by
      apply Fin.ext
      simp
    rw [h1, hx 0, map_one]

private lemma mooreBoundaries_conj_mem (G : SimpGroup) (n : Nat)
    {g x : G.obj n} (hg : g ∈ mooreSub G n) (hx : x ∈ mooreBoundaries G n) :
    g * x * g⁻¹ ∈ mooreBoundaries G n := by
  rw [mooreBoundaries, Subgroup.mem_map] at hx ⊢
  rcases hx with ⟨z, hz, rfl⟩
  refine ⟨G.degen n 0 g * z * (G.degen n 0 g)⁻¹, ?_, ?_⟩
  · rw [mem_mooreSub_succ_iff] at hz ⊢
    intro i
    simp only [map_mul, map_inv, hz i, mul_one]
    by_cases hi : i.val = 0
    · have his : i.succ = (0 : Fin (n + 1)).succ := by
        apply Fin.ext
        simp [hi]
      rw [his, G.face_degen_succ n 0 g, mul_inv_cancel]
    · cases n with
      | zero => omega
      | succ m =>
        have hgt : (0 : Fin (m + 2)).val + 1 < i.succ.val := by
          simp
          omega
        have hfd := G.face_degen_gt m i.succ 0 hgt g
        rw [hfd]
        rw [mem_mooreSub_succ_iff] at hg
        have hidx : (⟨i.succ.val - 1, by omega⟩ : Fin (m + 2)) =
            (⟨i.val - 1, by omega⟩ : Fin (m + 1)).succ := by
          apply Fin.ext
          simp
          omega
        rw [hidx, hg ⟨i.val - 1, by omega⟩, map_one, inv_one, mul_one]
  · simp only [map_mul, map_inv]
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := Fin.ext rfl
    rw [h0, G.face_degen_eq n 0 g]

private lemma mooreBoundaries_normal_in_mooreSub (G : SimpGroup) (n : Nat) :
    ((mooreBoundaries G n).subgroupOf (mooreSub G n)).Normal := by
  constructor
  intro x hx g
  change g.val * x.val * g.val⁻¹ ∈ mooreBoundaries G n
  exact mooreBoundaries_conj_mem G n g.property hx

/-! ### Part 2: Combinatorial relative homotopy groups & long exact sequence -/

private lemma relMooreBoundaries_le_relMooreCycles (G : SimpGroup) (H : SimpSubgroup G) (k : Nat) :
    relMooreBoundaries G H k ≤ relMooreCycles G H k := by
  refine sup_le ?_ ?_
  · intro x hx
    have hcyc := mooreBoundaries_le_mooreCycles G (k + 1) hx
    refine Subgroup.mem_inf.mpr ⟨hcyc.1, ?_⟩
    change G.face k 0 x ∈ subMooreSub G H k
    have hd0 : G.face k 0 x = 1 := hcyc.2
    rw [hd0]
    exact one_mem _
  · intro x hx
    refine Subgroup.mem_inf.mpr ⟨hx.2, ?_⟩
    change G.face k 0 x ∈ subMooreSub G H k
    refine Subgroup.mem_inf.mpr ⟨H.face_mem k 0 hx.1, ?_⟩
    exact mooreBoundaries_le_mooreSub G k (Subgroup.mem_map.mpr ⟨x, hx.2, rfl⟩)

private lemma mem_relMooreBoundaries_iff (G : SimpGroup) (H : SimpSubgroup G) (k : Nat)
    (x : G.obj (k + 1)) :
    x ∈ relMooreBoundaries G H k ↔
      ∃ b ∈ mooreBoundaries G (k + 1), ∃ h ∈ subMooreSub G H (k + 1), x = b * h := by
  constructor
  · intro hx
    let P : Subgroup (G.obj (k + 1)) :=
      { carrier := { y | ∃ b ∈ mooreBoundaries G (k + 1), ∃ h ∈ subMooreSub G H (k + 1), y = b * h }
        mul_mem' := by
          rintro _ _ ⟨b₁, hb₁, h₁, hh₁, rfl⟩ ⟨b₂, hb₂, h₂, hh₂, rfl⟩
          refine ⟨b₁ * (h₁ * b₂ * h₁⁻¹),
            mul_mem hb₁ (mooreBoundaries_conj_mem G (k + 1) hh₁.2 hb₂),
            h₁ * h₂, mul_mem hh₁ hh₂, ?_⟩
          simp only [mul_assoc, inv_mul_cancel_left]
        one_mem' := ⟨1, one_mem _, 1, one_mem _, (mul_one 1).symm⟩
        inv_mem' := by
          rintro _ ⟨b, hb, h, hh, rfl⟩
          refine ⟨h⁻¹ * b⁻¹ * h, ?_, h⁻¹, inv_mem hh, ?_⟩
          · have hconj := mooreBoundaries_conj_mem G (k + 1) (inv_mem hh.2) (inv_mem hb)
            simpa only [inv_inv] using hconj
          · simp only [mul_inv_rev, mul_assoc, mul_inv_cancel, mul_one] }
    have hle : relMooreBoundaries G H k ≤ P := by
      refine sup_le ?_ ?_
      · intro b hb
        exact ⟨b, hb, 1, one_mem _, (mul_one b).symm⟩
      · intro h hh
        exact ⟨1, one_mem _, h, hh, (one_mul h).symm⟩
    exact hle hx
  · rintro ⟨b, hb, h, hh, rfl⟩
    exact mul_mem (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right hh)

private lemma relMooreBoundaries_conj_mem (G : SimpGroup) (H : SimpSubgroup G) (k : Nat)
    {x r : G.obj (k + 1)} (hx : x ∈ relMooreCycles G H k) (hr : r ∈ relMooreBoundaries G H k) :
    x * r * x⁻¹ ∈ relMooreBoundaries G H k := by
  rw [mem_relMooreBoundaries_iff] at hr
  rcases hr with ⟨b, hb, h, hh, rfl⟩
  have hsplit : x * (b * h) * x⁻¹ = (x * b * x⁻¹) * (x * h * x⁻¹) := by
    simp only [mul_assoc, inv_mul_cancel_left]
  rw [hsplit]
  refine mul_mem (Subgroup.mem_sup_left (mooreBoundaries_conj_mem G (k + 1) hx.1 hb)) ?_
  let gx : G.obj (k + 1) := G.degen k 0 (G.face k 0 x)
  have hgx_sub : gx * h * gx⁻¹ ∈ subMooreSub G H (k + 1) := by
    have hgx_H : gx ∈ H.sub (k + 1) := H.degen_mem k 0 hx.2.1
    refine Subgroup.mem_inf.mpr ⟨mul_mem (mul_mem hgx_H hh.1) (inv_mem hgx_H), ?_⟩
    rw [mem_mooreSub_succ_iff]
    intro i
    have hh_m : G.face k i.succ h = 1 := (mem_mooreSub_succ_iff G k h).mp hh.2 i
    simp only [map_mul, map_inv, hh_m, mul_one, mul_inv_cancel]
  let y : G.obj (k + 1) := x * h * x⁻¹
  have hy_moore : y ∈ mooreSub G (k + 1) :=
    mul_mem (mul_mem hx.1 hh.2) (inv_mem hx.1)
  let w : G.obj (k + 2) :=
    G.degen (k + 1) 0 y *
      (G.degen (k + 1) ⟨1, by omega⟩ x * G.degen (k + 1) 0 h *
        (G.degen (k + 1) ⟨1, by omega⟩ x)⁻¹)⁻¹
  have hw_moore : w ∈ mooreSub G (k + 2) := by
    rw [mem_mooreSub_succ_iff]
    intro i
    simp only [w, map_mul, map_inv]
    by_cases hi0 : i.val = 0
    · have his : i.succ = (0 : Fin (k + 2)).succ := by apply Fin.ext; simp [hi0]
      have his1 : i.succ = (⟨1, by omega⟩ : Fin (k + 2)).castSucc := by apply Fin.ext; simp [hi0]
      rw [his, G.face_degen_succ (k + 1) 0 y, G.face_degen_succ (k + 1) 0 h]
      have h1eq : G.face (k + 1) (0 : Fin (k + 2)).succ (G.degen (k + 1) ⟨1, by omega⟩ x) = x := by
        rw [← his, his1]
        exact G.face_degen_eq (k + 1) ⟨1, by omega⟩ x
      rw [h1eq]
      exact mul_inv_cancel y
    · by_cases hi1 : i.val = 1
      · have his : i.succ = (⟨1, by omega⟩ : Fin (k + 2)).succ := by apply Fin.ext; simp [hi1]
        have hgt0 : (0 : Fin (k + 2)).val + 1 < i.succ.val := by simp [hi1]
        have hfd_y := G.face_degen_gt k i.succ 0 hgt0 y
        have hfd_h := G.face_degen_gt k i.succ 0 hgt0 h
        have hidx1 : (⟨i.succ.val - 1, by omega⟩ : Fin (k + 2)) = (0 : Fin (k + 1)).succ := by
          apply Fin.ext; simp [hi1]
        have hy1 : G.face k (0 : Fin (k + 1)).succ y = 1 :=
          (mem_mooreSub_succ_iff G k y).mp hy_moore 0
        have hh1 : G.face k (0 : Fin (k + 1)).succ h = 1 :=
          (mem_mooreSub_succ_iff G k h).mp hh.2 0
        rw [hfd_y, hfd_h, hidx1, hy1, hh1, map_one, his,
          G.face_degen_succ (k + 1) ⟨1, by omega⟩ x, mul_one, mul_inv_cancel, inv_one, mul_one]
      · have hgt0 : (0 : Fin (k + 2)).val + 1 < i.succ.val := by simp; omega
        have hgt1 : (⟨1, by omega⟩ : Fin (k + 2)).val + 1 < i.succ.val := by simp; omega
        have hfd_y := G.face_degen_gt k i.succ 0 hgt0 y
        have hfd_x := G.face_degen_gt k i.succ ⟨1, by omega⟩ hgt1 x
        have hfd_h := G.face_degen_gt k i.succ 0 hgt0 h
        have hidx : (⟨i.succ.val - 1, by omega⟩ : Fin (k + 2)) =
            (⟨i.val - 1, by omega⟩ : Fin (k + 1)).succ := by
          apply Fin.ext; simp; omega
        have hyi := (mem_mooreSub_succ_iff G k y).mp hy_moore ⟨i.val - 1, by omega⟩
        have hxi := (mem_mooreSub_succ_iff G k x).mp hx.1 ⟨i.val - 1, by omega⟩
        have hhi := (mem_mooreSub_succ_iff G k h).mp hh.2 ⟨i.val - 1, by omega⟩
        rw [hfd_y, hfd_x, hfd_h, hidx, hyi, hxi, hhi, map_one, map_one,
          mul_one, inv_one, mul_one, inv_one, mul_one]
  have hdw : G.face (k + 1) 0 w = y * (gx * h * gx⁻¹)⁻¹ := by
    simp only [w, map_mul, map_inv]
    have h0cs : (0 : Fin (k + 3)) = (0 : Fin (k + 2)).castSucc := Fin.ext rfl
    have hfd_lt := G.face_degen_lt k 0 ⟨1, by omega⟩ (by simp) x
    have hidx0 : (⟨(0 : Fin (k + 3)).val, by simp⟩ : Fin (k + 2)) = 0 := Fin.ext rfl
    have hidxj : (⟨(⟨1, by omega⟩ : Fin (k + 2)).val - 1, by omega⟩ : Fin (k + 1)) = 0 := by
      apply Fin.ext; simp
    rw [hidx0, hidxj] at hfd_lt
    rw [hfd_lt, h0cs, G.face_degen_eq (k + 1) 0 y, G.face_degen_eq (k + 1) 0 h]
  have heq : y = G.face (k + 1) 0 w * (gx * h * gx⁻¹) := by
    rw [hdw, inv_mul_cancel_right]
  change y ∈ relMooreBoundaries G H k
  rw [heq]
  exact mul_mem (Subgroup.mem_sup_left (Subgroup.mem_map.mpr ⟨w, hw_moore, rfl⟩))
    (Subgroup.mem_sup_right hgx_sub)

private lemma relMooreBoundaries_normal_in_relMooreCycles (G : SimpGroup) (H : SimpSubgroup G)
    (k : Nat) :
    ((relMooreBoundaries G H k).subgroupOf (relMooreCycles G H k)).Normal := by
  constructor
  intro r hr x
  change x.val * r.val * x.val⁻¹ ∈ relMooreBoundaries G H k
  exact relMooreBoundaries_conj_mem G H k x.property hr

private lemma les_exact_at_H_G (G : SimpGroup) (H : SimpSubgroup G) (k : Nat)
    (x : G.obj (k + 1)) (hx : x ∈ mooreCycles G (k + 1)) :
    x ∈ relMooreBoundaries G H k ↔
      ∃ b ∈ mooreBoundaries G (k + 1), ∃ h ∈ subMooreCycles G H (k + 1), x = b * h := by
  rw [mem_relMooreBoundaries_iff]
  constructor
  · rintro ⟨b, hb, h, hh, rfl⟩
    refine ⟨b, hb, h, Subgroup.mem_inf.mpr ⟨hh.1, Subgroup.mem_inf.mpr ⟨hh.2, ?_⟩⟩, rfl⟩
    rw [MonoidHom.mem_ker]
    have hbx : G.face k 0 (b * h) = 1 := hx.2
    have hb0 : G.face k 0 b = 1 := (mooreBoundaries_le_mooreCycles G (k + 1) hb).2
    rw [map_mul, hb0, one_mul] at hbx
    exact hbx
  · rintro ⟨b, hb, h, hh, rfl⟩
    exact ⟨b, hb, h, Subgroup.mem_inf.mpr ⟨hh.1, hh.2.1⟩, rfl⟩

private lemma les_exact_at_rel (G : SimpGroup) (H : SimpSubgroup G) (k : Nat)
    (x : G.obj (k + 1)) (hx : x ∈ relMooreCycles G H k) :
    G.face k 0 x ∈ subMooreBoundaries G H k ↔
      ∃ y ∈ mooreCycles G (k + 1), ∃ r ∈ relMooreBoundaries G H k, x = y * r := by
  constructor
  · intro hmem
    rw [subMooreBoundaries, Subgroup.mem_map] at hmem
    rcases hmem with ⟨h, hh, hdh⟩
    refine ⟨x * h⁻¹, Subgroup.mem_inf.mpr ⟨mul_mem hx.1 (inv_mem hh.2), ?_⟩,
      h, Subgroup.mem_sup_right hh, (inv_mul_cancel_right x h).symm⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, hdh, mul_inv_cancel]
  · rintro ⟨y, hy, r, hr, rfl⟩
    rw [mem_relMooreBoundaries_iff] at hr
    rcases hr with ⟨b, hb, h, hh, rfl⟩
    rw [subMooreBoundaries, Subgroup.mem_map]
    refine ⟨h, hh, ?_⟩
    have hy0 : G.face k 0 y = 1 := hy.2
    have hb0 : G.face k 0 b = 1 := (mooreBoundaries_le_mooreCycles G (k + 1) hb).2
    simp only [map_mul, hy0, hb0, one_mul]

private lemma les_exact_at_H_H (G : SimpGroup) (H : SimpSubgroup G) (k : Nat)
    (y : G.obj k) (hy : y ∈ subMooreCycles G H k) :
    y ∈ mooreBoundaries G k ↔ ∃ x ∈ relMooreCycles G H k, G.face k 0 x = y := by
  constructor
  · intro hmem
    rw [mooreBoundaries, Subgroup.mem_map] at hmem
    rcases hmem with ⟨x, hx, rfl⟩
    have hy_sub : G.face k 0 x ∈ subMooreSub G H k := by
      cases k with
      | zero => exact Subgroup.mem_inf.mpr ⟨hy.1, trivial⟩
      | succ m => exact Subgroup.mem_inf.mpr ⟨hy.1, hy.2.1⟩
    exact ⟨x, Subgroup.mem_inf.mpr ⟨hx, hy_sub⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact Subgroup.mem_map.mpr ⟨x, hx.1, rfl⟩

/-! ### Part 3: Exactness of the Moore functor for normal simplicial subgroups -/

private lemma normalClosureSub_eq_self {A : Type} [Group A] (S : Subgroup A) (hS : S.Normal) :
    normalClosureSub S = S := by
  apply le_antisymm
  · exact sInf_le ⟨hS, le_refl S⟩
  · exact le_sInf (fun _ hN => hN.2)

private lemma simpNormClos_eq_of_normal (G : SimpGroup) (H : SimpSubgroup G)
    (hH : ∀ n, (H.sub n).Normal) (n : Nat) :
    simpNormClos G H n = H.sub n :=
  normalClosureSub_eq_self (H.sub n) (hH n)

private lemma mooreNormClosAmb_eq_of_normal (G : SimpGroup) (H : SimpSubgroup G)
    (hH : ∀ n, (H.sub n).Normal) (n : Nat) :
    mooreNormClosAmb G H n = subMooreSub G H n := by
  have hNsub : ((H.sub n).subgroupOf (mooreSub G n)).Normal := by
    constructor
    intro x hx g
    change g.val * x.val * g.val⁻¹ ∈ H.sub n
    exact (hH n).conj_mem x.val hx g.val
  unfold mooreNormClosAmb
  rw [normalClosureSub_eq_self ((H.sub n).subgroupOf (mooreSub G n)) hNsub]
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype, subMooreSub,
    Subgroup.mem_inf]
  constructor
  · rintro ⟨⟨x, hxm⟩, hxH, rfl⟩
    exact ⟨hxH, hxm⟩
  · rintro ⟨hyH, hym⟩
    exact ⟨⟨y, hym⟩, hyH, rfl⟩

private lemma moore_exact_of_normal (G : SimpGroup) (H : SimpSubgroup G)
    (hH : ∀ n, (H.sub n).Normal) (n : Nat) (g : G.obj n)
    (hg : g ∈ simpNormClosMoore G H n) :
    ∃ g' ∈ mooreSub G n, g⁻¹ * g' ∈ H.sub n := by
  cases n with
  | zero =>
    exact ⟨g, trivial, by rw [inv_mul_cancel]; exact one_mem _⟩
  | succ m =>
    have hg_faces : ∀ i : Fin (m + 1), G.face m i.succ g ∈ H.sub m := by
      intro i
      have hi : g ∈ (simpNormClos G H m).comap (G.face m i.succ) :=
        Subgroup.mem_iInf.mp hg i
      rwa [Subgroup.mem_comap, simpNormClos_eq_of_normal G H hH m] at hi
    suffices hstep : ∀ r : Nat, r ≤ m + 1 →
        ∃ g' : G.obj (m + 1), g⁻¹ * g' ∈ H.sub (m + 1) ∧
          ∀ i : Fin (m + 1), r ≤ i.val → G.face m i.succ g' = 1 by
      rcases hstep 0 (Nat.zero_le _) with ⟨g', hgg', hfaces⟩
      refine ⟨g', ?_, hgg'⟩
      rw [mem_mooreSub_succ_iff]
      intro i
      exact hfaces i (Nat.zero_le _)
    have hdown : ∀ d : Nat, d ≤ m + 1 →
        ∃ g' : G.obj (m + 1), g⁻¹ * g' ∈ H.sub (m + 1) ∧
          ∀ i : Fin (m + 1), (m + 1) - d ≤ i.val → G.face m i.succ g' = 1 := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨g, by rw [inv_mul_cancel]; exact one_mem _, ?_⟩
        intro i hi
        omega
      | succ d ih =>
        intro hd
        rcases ih (by omega) with ⟨g', hgg', hfaces⟩
        let r : Nat := m - d
        have hr_lt : r < m + 1 := by omega
        have hr_eq : m + 1 - (d + 1) = r := by omega
        have hface_r_mem : G.face m (⟨r, hr_lt⟩ : Fin (m + 1)).succ g' ∈ H.sub m := by
          have h1 := hg_faces ⟨r, hr_lt⟩
          have h2 := H.face_mem m (⟨r, hr_lt⟩ : Fin (m + 1)).succ hgg'
          have hmul : G.face m (⟨r, hr_lt⟩ : Fin (m + 1)).succ g *
              G.face m (⟨r, hr_lt⟩ : Fin (m + 1)).succ (g⁻¹ * g') =
              G.face m (⟨r, hr_lt⟩ : Fin (m + 1)).succ g' := by
            rw [← map_mul, mul_inv_cancel_left]
          rw [← hmul]
          exact mul_mem h1 h2
        let corr : G.obj (m + 1) :=
          G.degen m ⟨r, hr_lt⟩ (G.face m (⟨r, hr_lt⟩ : Fin (m + 1)).succ g')
        refine ⟨g' * corr⁻¹, ?_, ?_⟩
        · have hcorr_H : corr ∈ H.sub (m + 1) := H.degen_mem m ⟨r, hr_lt⟩ hface_r_mem
          have heq : g⁻¹ * (g' * corr⁻¹) = (g⁻¹ * g') * corr⁻¹ := (mul_assoc _ _ _).symm
          rw [heq]
          exact mul_mem hgg' (inv_mem hcorr_H)
        · intro i hi
          rw [hr_eq] at hi
          simp only [map_mul, map_inv]
          by_cases hir : i.val = r
          · have hieq : i = ⟨r, hr_lt⟩ := Fin.ext hir
            rw [hieq]
            simp only [corr, G.face_degen_succ m ⟨r, hr_lt⟩, mul_inv_cancel]
          · have hi_gt : m + 1 - d ≤ i.val := by omega
            have hgi : G.face m i.succ g' = 1 := hfaces i hi_gt
            rw [hgi, one_mul, inv_eq_one]
            cases m with
            | zero => omega
            | succ m' =>
              have hgt : (⟨r, hr_lt⟩ : Fin (m' + 2)).val + 1 < i.succ.val := by
                simp
                omega
              have hfd := G.face_degen_gt m' i.succ ⟨r, hr_lt⟩ hgt
                (G.face (m' + 1) (⟨r, hr_lt⟩ : Fin (m' + 2)).succ g')
              simp only [corr]
              rw [hfd]
              have hff := G.face_face m' (⟨r, hr_lt⟩ : Fin (m' + 2)).succ i.succ
                (by simp; omega) g'
              have hidx2 : (⟨i.succ.val - 1, by omega⟩ : Fin (m' + 2)) =
                  (⟨i.val, by omega⟩ : Fin (m' + 2)) := by
                apply Fin.ext; simp
              rw [hidx2] at hff ⊢
              rw [← hff, hgi, map_one, map_one]
    intro r hr
    rcases hdown (m + 1 - r) (by omega) with ⟨g', hgg', hfaces⟩
    refine ⟨g', hgg', ?_⟩
    intro i hi
    exact hfaces i (by omega)

private lemma mem_simpNormClosBoundaries_iff_of_normal (G : SimpGroup) (H : SimpSubgroup G)
    (hH : ∀ n, (H.sub n).Normal) (k : Nat) (x : G.obj (k + 1)) :
    x ∈ simpNormClosBoundaries G H k ↔
      ∃ b ∈ mooreBoundaries G (k + 1), ∃ h ∈ H.sub (k + 1), x = b * h := by
  have hB : simpNormClosBoundaries G H k =
      (simpNormClosMoore G H (k + 2)).map (G.face (k + 1) 0) ⊔ H.sub (k + 1) := by
    unfold simpNormClosBoundaries
    rw [simpNormClos_eq_of_normal G H hH (k + 1)]
  rw [hB]
  constructor
  · intro hx
    let P : Subgroup (G.obj (k + 1)) :=
      { carrier := { y | ∃ b ∈ mooreBoundaries G (k + 1), ∃ h ∈ H.sub (k + 1), y = b * h }
        mul_mem' := by
          rintro _ _ ⟨b₁, hb₁, h₁, hh₁, rfl⟩ ⟨b₂, hb₂, h₂, hh₂, rfl⟩
          refine ⟨b₁ * b₂, mul_mem hb₁ hb₂, (b₂⁻¹ * h₁ * b₂) * h₂,
            mul_mem ((hH (k + 1)).conj_mem' h₁ hh₁ b₂) hh₂, ?_⟩
          simp only [mul_assoc, mul_inv_cancel_left]
        one_mem' := ⟨1, one_mem _, 1, one_mem _, (mul_one 1).symm⟩
        inv_mem' := by
          rintro _ ⟨b, hb, h, hh, rfl⟩
          refine ⟨b⁻¹, inv_mem hb, b * h⁻¹ * b⁻¹,
            (hH (k + 1)).conj_mem h⁻¹ (inv_mem hh) b, ?_⟩
          simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] }
    have hle : (simpNormClosMoore G H (k + 2)).map (G.face (k + 1) 0) ⊔ H.sub (k + 1) ≤ P := by
      refine sup_le ?_ ?_
      · intro y hy
        rw [Subgroup.mem_map] at hy
        rcases hy with ⟨z, hz, rfl⟩
        rcases moore_exact_of_normal G H hH (k + 2) z hz with ⟨z', hz', hzz'⟩
        refine ⟨G.face (k + 1) 0 z', Subgroup.mem_map.mpr ⟨z', hz', rfl⟩,
          G.face (k + 1) 0 (z'⁻¹ * z), H.face_mem (k + 1) 0 (by
            have : (z⁻¹ * z')⁻¹ = z'⁻¹ * z := by simp only [mul_inv_rev, inv_inv]
            rw [← this]
            exact inv_mem hzz'), ?_⟩
        rw [← map_mul, mul_inv_cancel_left]
      · intro h hh
        exact ⟨1, one_mem _, h, hh, (one_mul h).symm⟩
    exact hle hx
  · rintro ⟨b, hb, h, hh, rfl⟩
    rw [mooreBoundaries, Subgroup.mem_map] at hb
    rcases hb with ⟨z, hz, rfl⟩
    have hz' : z ∈ simpNormClosMoore G H (k + 2) := by
      rw [simpNormClosMoore, Subgroup.mem_iInf]
      intro i
      rw [Subgroup.mem_comap, simpNormClos_eq_of_normal G H hH (k + 1)]
      rw [(mem_mooreSub_succ_iff G (k + 1) z).mp hz i]
      exact one_mem _
    exact mul_mem (Subgroup.mem_sup_left (Subgroup.mem_map.mpr ⟨z, hz', rfl⟩))
      (Subgroup.mem_sup_right hh)

private lemma simpNormClosBoundaries_normal_of_normal (G : SimpGroup) (H : SimpSubgroup G)
    (hH : ∀ n, (H.sub n).Normal) (k : Nat) :
    ((simpNormClosBoundaries G H k).subgroupOf (simpNormClosCycles G H k)).Normal := by
  constructor
  intro r hr x
  change r.val ∈ simpNormClosBoundaries G H k at hr
  change x.val * r.val * x.val⁻¹ ∈ simpNormClosBoundaries G H k
  rw [mem_simpNormClosBoundaries_iff_of_normal G H hH k] at hr ⊢
  rcases hr with ⟨b, hb, h, hh, hreq⟩
  rcases moore_exact_of_normal G H hH (k + 1) x.val x.property.1 with ⟨x', hx', hxx'⟩
  have hxh : x'⁻¹ * x.val ∈ H.sub (k + 1) := by
    have : (x.val⁻¹ * x')⁻¹ = x'⁻¹ * x.val := by simp only [mul_inv_rev, inv_inv]
    rw [← this]
    exact inv_mem hxx'
  let b' := x' * b * x'⁻¹
  have hb' : b' ∈ mooreBoundaries G (k + 1) := mooreBoundaries_conj_mem G (k + 1) hx' hb
  have hrem : b'⁻¹ * (x.val * r.val * x.val⁻¹) ∈ H.sub (k + 1) := by
    rw [hreq]
    let u := x'⁻¹ * x.val
    have hx_eq : x.val = x' * u := (mul_inv_cancel_left x' x.val).symm
    have heq : b'⁻¹ * (x.val * (b * h) * x.val⁻¹) =
        (x' * (b⁻¹ * u * b) * x'⁻¹) * (x' * h * x'⁻¹) * (x' * u⁻¹ * x'⁻¹) := by
      simp only [b', hx_eq, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    rw [heq]
    have h1a : b⁻¹ * u * b ∈ H.sub (k + 1) := (hH (k + 1)).conj_mem' u hxh b
    have h1 : x' * (b⁻¹ * u * b) * x'⁻¹ ∈ H.sub (k + 1) := (hH (k + 1)).conj_mem _ h1a x'
    have h2 : x' * h * x'⁻¹ ∈ H.sub (k + 1) := (hH (k + 1)).conj_mem h hh x'
    have h3 : x' * u⁻¹ * x'⁻¹ ∈ H.sub (k + 1) := (hH (k + 1)).conj_mem u⁻¹ (inv_mem hxh) x'
    exact mul_mem (mul_mem h1 h2) h3
  exact ⟨b', hb', b'⁻¹ * (x.val * r.val * x.val⁻¹), hrem, (mul_inv_cancel_left b' _).symm⟩

private lemma normal_quotient_iso (G : SimpGroup) (H : SimpSubgroup G)
    (hH : ∀ n, (H.sub n).Normal) (k : Nat) :
    ∃ (hN1 : ((relMooreBoundaries G H k).subgroupOf (relMooreCycles G H k)).Normal)
      (hN2 : ((simpNormClosBoundaries G H k).subgroupOf (simpNormClosCycles G H k)).Normal),
      letI := hN1
      letI := hN2
      Nonempty
        ((relMooreCycles G H k ⧸
            (relMooreBoundaries G H k).subgroupOf (relMooreCycles G H k)) ≃*
         (simpNormClosCycles G H k ⧸
            (simpNormClosBoundaries G H k).subgroupOf (simpNormClosCycles G H k))) := by
  have hN1 := relMooreBoundaries_normal_in_relMooreCycles G H k
  have hN2 := simpNormClosBoundaries_normal_of_normal G H hH k
  refine ⟨hN1, hN2, ?_⟩
  have hle_cyc : relMooreCycles G H k ≤ simpNormClosCycles G H k := by
    intro x hx
    refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
    · rw [simpNormClosMoore, Subgroup.mem_iInf]
      intro i
      rw [Subgroup.mem_comap, simpNormClos_eq_of_normal G H hH k,
        (mem_mooreSub_succ_iff G k x).mp hx.1 i]
      exact one_mem _
    · rw [Subgroup.mem_comap, simpNormClos_eq_of_normal G H hH k]
      exact hx.2.1
  let B1 := (relMooreBoundaries G H k).subgroupOf (relMooreCycles G H k)
  let B2 := (simpNormClosBoundaries G H k).subgroupOf (simpNormClosCycles G H k)
  let incl : relMooreCycles G H k →* simpNormClosCycles G H k := Subgroup.inclusion hle_cyc
  let mk2 := @QuotientGroup.mk' _ _ B2 hN2
  let comp : relMooreCycles G H k →* (simpNormClosCycles G H k ⧸ B2) := mk2.comp incl
  have hker : B1 ≤ comp.ker := by
    intro x hx
    change x.val ∈ relMooreBoundaries G H k at hx
    rw [MonoidHom.mem_ker]
    change (QuotientGroup.mk ⟨x.val, hle_cyc x.property⟩ : simpNormClosCycles G H k ⧸ B2) = 1
    rw [QuotientGroup.eq_one_iff]
    change x.val ∈ simpNormClosBoundaries G H k
    rw [mem_relMooreBoundaries_iff] at hx
    rcases hx with ⟨b, hb, h, hh, hxeq⟩
    rw [mem_simpNormClosBoundaries_iff_of_normal G H hH k]
    exact ⟨b, hb, h, hh.1, hxeq⟩
  let Φ : (relMooreCycles G H k ⧸ B1) →* (simpNormClosCycles G H k ⧸ B2) :=
    @QuotientGroup.lift _ _ _ _ B1 hN1 comp hker
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H x =>
      have hq' : (QuotientGroup.mk ⟨x.val, hle_cyc x.property⟩ :
          simpNormClosCycles G H k ⧸ B2) = 1 := hq
      rw [QuotientGroup.eq_one_iff] at hq' ⊢
      change x.val ∈ simpNormClosBoundaries G H k at hq'
      change x.val ∈ relMooreBoundaries G H k
      rw [mem_simpNormClosBoundaries_iff_of_normal G H hH k] at hq'
      rcases hq' with ⟨b, hb, h, hh, hxeq⟩
      have hh_moore : h ∈ mooreSub G (k + 1) := by
        have hb_moore : b ∈ mooreSub G (k + 1) := mooreBoundaries_le_mooreSub G (k + 1) hb
        have heq : h = b⁻¹ * x.val := by rw [hxeq, inv_mul_cancel_left]
        rw [heq]
        exact mul_mem (inv_mem hb_moore) x.property.1
      rw [mem_relMooreBoundaries_iff]
      exact ⟨b, hb, h, Subgroup.mem_inf.mpr ⟨hh, hh_moore⟩, hxeq⟩
  have hsurj : Function.Surjective Φ := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H y =>
      rcases moore_exact_of_normal G H hH (k + 1) y.val y.property.1 with ⟨y', hy', hyy'⟩
      have hy'_cyc : y' ∈ relMooreCycles G H k := by
        refine Subgroup.mem_inf.mpr ⟨hy', Subgroup.mem_inf.mpr ⟨?_,
          mooreBoundaries_le_mooreSub G k (Subgroup.mem_map.mpr ⟨y', hy', rfl⟩)⟩⟩
        have hy0 : G.face k 0 y.val ∈ H.sub k := by
          have h : G.face k 0 y.val ∈ simpNormClos G H k := y.property.2
          rwa [simpNormClos_eq_of_normal G H hH k] at h
        have hyy'0 : G.face k 0 (y.val⁻¹ * y') ∈ H.sub k := H.face_mem k 0 hyy'
        have heq : G.face k 0 y' = G.face k 0 y.val * G.face k 0 (y.val⁻¹ * y') := by
          rw [← map_mul, mul_inv_cancel_left]
        rw [heq]
        exact mul_mem hy0 hyy'0
      refine ⟨QuotientGroup.mk ⟨y', hy'_cyc⟩, ?_⟩
      change (QuotientGroup.mk ⟨y', hle_cyc hy'_cyc⟩ : simpNormClosCycles G H k ⧸ B2) =
        QuotientGroup.mk y
      rw [QuotientGroup.eq]
      change y'⁻¹ * y.val ∈ simpNormClosBoundaries G H k
      rw [mem_simpNormClosBoundaries_iff_of_normal G H hH k]
      refine ⟨1, one_mem _, y'⁻¹ * y.val, ?_, (one_mul _).symm⟩
      have : (y.val⁻¹ * y')⁻¹ = y'⁻¹ * y.val := by simp only [mul_inv_rev, inv_inv]
      rw [← this]
      exact inv_mem hyy'
  exact ⟨MulEquiv.ofBijective Φ ⟨hinj, hsurj⟩⟩

/-! ### Part 4: Explicit counterexample `(E(A₄), Δ(K))` refuting Question 1 -/

private inductive C3 where
  | z0 | z1 | z2
deriving DecidableEq

/-- Alternating group `A₄ ≅ (Bool × Bool) ⋊ C₃`. -/
private structure A4 where
  r : C3
  x : Bool
  y : Bool
deriving DecidableEq

private def act3 : C3 → Bool × Bool → Bool × Bool
  | C3.z0, p => p
  | C3.z1, (x, y) => (y, xor x y)
  | C3.z2, (x, y) => (xor x y, x)

private def neg3 : C3 → C3
  | C3.z0 => C3.z0
  | C3.z1 => C3.z2
  | C3.z2 => C3.z1

private def add3 : C3 → C3 → C3
  | C3.z0, b => b
  | C3.z1, C3.z0 => C3.z1
  | C3.z1, C3.z1 => C3.z2
  | C3.z1, C3.z2 => C3.z0
  | C3.z2, C3.z0 => C3.z2
  | C3.z2, C3.z1 => C3.z0
  | C3.z2, C3.z2 => C3.z1

private def a4Mul (g h : A4) : A4 :=
  let p := act3 g.r (h.x, h.y)
  ⟨add3 g.r h.r, xor g.x p.1, xor g.y p.2⟩

private def a4One : A4 := ⟨C3.z0, false, false⟩

private def a4Inv (g : A4) : A4 :=
  let r' := neg3 g.r
  let p := act3 r' (g.x, g.y)
  ⟨r', p.1, p.2⟩

private lemma act3_add3 (a b : C3) (p : Bool × Bool) :
    act3 (add3 a b) p = act3 a (act3 b p) := by
  rcases p with ⟨x, y⟩
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

private lemma act3_xor (a : C3) (p q : Bool × Bool) :
    act3 a (xor p.1 q.1, xor p.2 q.2) =
      (xor (act3 a p).1 (act3 a q).1, xor (act3 a p).2 (act3 a q).2) := by
  rcases p with ⟨x1, y1⟩
  rcases q with ⟨x2, y2⟩
  cases a <;> cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> rfl

private lemma add3_assoc (a b c : C3) : add3 (add3 a b) c = add3 a (add3 b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma a4Mul_assoc (a b c : A4) : a4Mul (a4Mul a b) c = a4Mul a (a4Mul b c) := by
  rcases a with ⟨ra, xa, ya⟩
  rcases b with ⟨rb, xb, yb⟩
  rcases c with ⟨rc, xc, yc⟩
  simp only [a4Mul, act3_add3]
  rw [add3_assoc, act3_xor ra (xb, yb) (act3 rb (xc, yc)), Bool.xor_assoc, Bool.xor_assoc]

private lemma a4_one_mul (a : A4) : a4Mul a4One a = a := by
  rcases a with ⟨r, x, y⟩
  cases r <;> cases x <;> cases y <;> rfl

private lemma a4_mul_one (a : A4) : a4Mul a a4One = a := by
  rcases a with ⟨r, x, y⟩
  cases r <;> cases x <;> cases y <;> rfl

private lemma a4_inv_mul_cancel (a : A4) : a4Mul (a4Inv a) a = a4One := by
  rcases a with ⟨r, x, y⟩
  cases r <;> cases x <;> cases y <;> rfl

private instance : Group A4 where
  mul := a4Mul
  one := a4One
  inv := a4Inv
  mul_assoc := a4Mul_assoc
  one_mul := a4_one_mul
  mul_one := a4_mul_one
  inv_mul_cancel := a4_inv_mul_cancel

private def deleteIdx {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) : Fin (n + 2) :=
  if h : j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

private def dupIdx {n : Nat} (i : Fin (n + 1)) (j : Fin (n + 2)) : Fin (n + 1) :=
  if h : j.val ≤ i.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩

private lemma deleteIdx_val {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (deleteIdx i j).val = if j.val < i.val then j.val else j.val + 1 := by
  unfold deleteIdx
  split_ifs <;> rfl

private lemma dupIdx_val {n : Nat} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (dupIdx i j).val = if j.val ≤ i.val then j.val else j.val - 1 := by
  unfold dupIdx
  split_ifs <;> rfl

private def egFace (M : Type) [Group M] (n : Nat) (i : Fin (n + 2)) :
    (Fin (n + 2) → M) →* (Fin (n + 1) → M) where
  toFun f j := f (deleteIdx i j)
  map_one' := rfl
  map_mul' _ _ := rfl

private def egDegen (M : Type) [Group M] (n : Nat) (i : Fin (n + 1)) :
    (Fin (n + 1) → M) →* (Fin (n + 2) → M) where
  toFun f j := f (dupIdx i j)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Contractible simplicial group `E(M)` with `E(M)_n = (Fin (n + 1) → M)`. -/
private def EG (M : Type) [Group M] : SimpGroup where
  obj n := Fin (n + 1) → M
  grp _ := inferInstance
  face := egFace M
  degen := egDegen M
  face_face := by
    intro n i j hij f
    funext k
    simp only [egFace, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 1
    apply Fin.ext
    simp only [deleteIdx_val]
    split_ifs <;> omega
  face_degen_lt := by
    intro n i j hij f
    funext k
    simp only [egFace, egDegen, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 1
    apply Fin.ext
    simp only [deleteIdx_val, dupIdx_val]
    split_ifs <;> omega
  face_degen_eq := by
    intro n j f
    funext k
    simp only [egFace, egDegen, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 1
    apply Fin.ext
    simp only [deleteIdx_val, dupIdx_val, Fin.val_castSucc]
    split_ifs <;> omega
  face_degen_succ := by
    intro n j f
    funext k
    simp only [egFace, egDegen, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 1
    apply Fin.ext
    simp only [deleteIdx_val, dupIdx_val, Fin.val_succ]
    split_ifs <;> omega
  face_degen_gt := by
    intro n i j hij f
    funext k
    simp only [egFace, egDegen, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 1
    apply Fin.ext
    simp only [deleteIdx_val, dupIdx_val]
    split_ifs <;> omega
  degen_degen := by
    intro n i j hij f
    funext k
    simp only [egDegen, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 1
    apply Fin.ext
    simp only [dupIdx_val, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

/-- Non-normal subgroup `K = {1, (z0, true, false)} ≅ ℤ/2ℤ` of `A₄`. -/
private def KSub : Subgroup A4 where
  carrier := { g | g.r = C3.z0 ∧ g.y = false }
  mul_mem' := by
    rintro ⟨ra, xa, ya⟩ ⟨rb, xb, yb⟩ ⟨hra, hya⟩ ⟨hrb, hyb⟩
    subst hra; subst hya; subst hrb; subst hyb
    exact ⟨rfl, rfl⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    rintro ⟨r, x, y⟩ ⟨hr, hy⟩
    subst hr; subst hy
    exact ⟨rfl, rfl⟩

/-- Normal Klein four-subgroup `V₄ = {g ∈ A₄ | g.r = z0} ⊴ A₄`. -/
private def V4Sub : Subgroup A4 where
  carrier := { g | g.r = C3.z0 }
  mul_mem' := by
    rintro ⟨ra, xa, ya⟩ ⟨rb, xb, yb⟩ hra hrb
    subst hra; subst hrb
    exact rfl
  one_mem' := rfl
  inv_mem' := by
    rintro ⟨r, x, y⟩ hr
    subst hr
    exact rfl

private lemma V4Sub_normal : V4Sub.Normal := by
  constructor
  rintro ⟨r, x, y⟩ hr ⟨rg, xg, yg⟩
  change r = C3.z0 at hr
  subst hr
  change add3 (add3 rg C3.z0) (neg3 rg) = C3.z0
  cases rg <;> rfl

/-- Constant diagonal simplicial subgroup `Δ(K) ≤ E(A₄)`. -/
private def diagK : SimpSubgroup (EG A4) where
  sub n :=
    { carrier := { f | (∀ i j : Fin (n + 1), f i = f j) ∧ f 0 ∈ KSub }
      mul_mem' := by
        rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
        exact ⟨fun i j => by show f i * g i = f j * g j; rw [hf1 i j, hg1 i j],
          mul_mem hf2 hg2⟩
      one_mem' := ⟨fun _ _ => rfl, one_mem KSub⟩
      inv_mem' := by
        rintro f ⟨hf1, hf2⟩
        exact ⟨fun i j => by show (f i)⁻¹ = (f j)⁻¹; rw [hf1 i j], inv_mem hf2⟩ }
  face_mem := by
    intro n i f ⟨hf1, hf2⟩
    refine ⟨fun a b => hf1 _ _, ?_⟩
    show f (deleteIdx i 0) ∈ KSub
    rw [hf1 (deleteIdx i 0) 0]
    exact hf2
  degen_mem := by
    intro n i f ⟨hf1, hf2⟩
    refine ⟨fun a b => hf1 _ _, ?_⟩
    show f (dupIdx i 0) ∈ KSub
    rw [hf1 (dupIdx i 0) 0]
    exact hf2

private lemma egA4_mooreSub_1 (f : (EG A4).obj 1) :
    f ∈ mooreSub (EG A4) 1 ↔ f 0 = 1 := by
  rw [mem_mooreSub_succ_iff]
  constructor
  · intro hf
    exact congrFun (hf 0) 0
  · intro hf i
    rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      funext j
      rcases j with ⟨j, hj⟩
      match j with
      | 0 => exact hf

private lemma egA4_mooreSub_2 (f : (EG A4).obj 2) :
    f ∈ mooreSub (EG A4) 2 ↔ f = 1 := by
  rw [mem_mooreSub_succ_iff]
  constructor
  · intro hf
    funext j
    have h10 : f 0 = 1 := congrFun (hf 0) 0
    have h11 : f 2 = 1 := congrFun (hf 0) 1
    have h21 : f 1 = 1 := congrFun (hf 1) 1
    rcases j with ⟨j, hj⟩
    match j with
    | 0 => exact h10
    | 1 => exact h21
    | 2 => exact h11
  · rintro rfl i
    exact map_one _

private lemma egA4_mooreBoundaries_1 : mooreBoundaries (EG A4) 1 = ⊥ := by
  ext f
  simp only [Subgroup.mem_bot]
  constructor
  · intro hf
    rw [mooreBoundaries, Subgroup.mem_map] at hf
    rcases hf with ⟨z, hz, rfl⟩
    rw [egA4_mooreSub_2] at hz
    rw [hz, map_one]
  · rintro rfl
    exact one_mem (mooreBoundaries (EG A4) 1)

private lemma egA4_subMooreSub_1 : subMooreSub (EG A4) diagK 1 = ⊥ := by
  ext f
  simp only [subMooreSub, Subgroup.mem_inf, Subgroup.mem_bot]
  constructor
  · rintro ⟨⟨hconst, _⟩, hm⟩
    rw [egA4_mooreSub_1] at hm
    funext j
    rw [hconst j 0, hm]
    rfl
  · rintro rfl
    exact ⟨one_mem _, one_mem _⟩

private lemma egA4_relMooreBoundaries_0 : relMooreBoundaries (EG A4) diagK 0 = ⊥ := by
  unfold relMooreBoundaries
  rw [egA4_mooreBoundaries_1, egA4_subMooreSub_1, bot_sup_eq]

private lemma egA4_relMooreCycles_0 (f : (EG A4).obj 1) :
    f ∈ relMooreCycles (EG A4) diagK 0 ↔ f 0 = 1 ∧ f 1 ∈ KSub := by
  rw [relMooreCycles, Subgroup.mem_inf, egA4_mooreSub_1, Subgroup.mem_comap,
    subMooreSub, Subgroup.mem_inf]
  constructor
  · rintro ⟨h0, ⟨_, hK⟩, _⟩
    exact ⟨h0, hK⟩
  · rintro ⟨h0, hK⟩
    refine ⟨h0, ⟨fun a b => ?_, hK⟩, trivial⟩
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    match a, b with
    | 0, 0 => rfl

private lemma egA4_V4_le_normalClosure_K :
    V4Sub ≤ normalClosureSub KSub := by
  refine le_sInf ?_
  rintro N ⟨hN, hK⟩
  have h10 : (⟨C3.z0, true, false⟩ : A4) ∈ N := hK ⟨rfl, rfl⟩
  have h01 : (⟨C3.z0, false, true⟩ : A4) ∈ N :=
    hN.conj_mem ⟨C3.z0, true, false⟩ h10 ⟨C3.z1, false, false⟩
  have h11 : (⟨C3.z0, true, true⟩ : A4) ∈ N :=
    hN.conj_mem ⟨C3.z0, true, false⟩ h10 ⟨C3.z2, false, false⟩
  rintro ⟨r, x, y⟩ hr
  change r = C3.z0 at hr
  subst hr
  cases x <;> cases y
  · exact one_mem N
  · exact h01
  · exact h10
  · exact h11

private lemma egA4_mooreNormClosAmb_0 (f : (EG A4).obj 0) :
    f ∈ mooreNormClosAmb (EG A4) diagK 0 ↔ f 0 ∈ V4Sub := by
  let V4_0 : Subgroup ((EG A4).obj 0) :=
    { carrier := { g | g 0 ∈ V4Sub }
      mul_mem' := fun {a b} ha hb => show a 0 * b 0 ∈ V4Sub from mul_mem ha hb
      one_mem' := one_mem V4Sub
      inv_mem' := fun {a} ha => show (a 0)⁻¹ ∈ V4Sub from inv_mem ha }
  have hV4_0_norm : V4_0.Normal := by
    constructor
    intro g hg a
    exact V4Sub_normal.conj_mem (g 0) hg (a 0)
  have hV4_0_top_norm : (V4_0.subgroupOf (mooreSub (EG A4) 0)).Normal := by
    constructor
    intro g hg a
    exact hV4_0_norm.conj_mem g.val hg a.val
  constructor
  · intro hf
    rw [mooreNormClosAmb, Subgroup.mem_map] at hf
    rcases hf with ⟨⟨g, _⟩, hgN, rfl⟩
    have hle : normalClosureSub ((diagK.sub 0).subgroupOf (mooreSub (EG A4) 0)) ≤
        V4_0.subgroupOf (mooreSub (EG A4) 0) := by
      refine sInf_le ⟨hV4_0_top_norm, ?_⟩
      rintro ⟨u, _⟩ ⟨_, huK⟩
      exact huK.1
    exact hle hgN
  · intro hf0
    rw [mooreNormClosAmb, Subgroup.mem_map]
    refine ⟨⟨f, trivial⟩, ?_, rfl⟩
    refine Subgroup.mem_sInf.mpr ?_
    rintro N ⟨hN, hsub⟩
    let emb : A4 →* mooreSub (EG A4) 0 :=
      { toFun := fun a => ⟨fun _ => a, trivial⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let N_A4 : Subgroup A4 := N.comap emb
    have hN_A4_norm : N_A4.Normal := by
      constructor
      intro a ha b
      exact hN.conj_mem ⟨fun _ => a, trivial⟩ ha ⟨fun _ => b, trivial⟩
    have hK_le : KSub ≤ N_A4 := by
      intro a ha
      exact hsub ⟨fun _ _ => rfl, ha⟩
    have hf0_in : f 0 ∈ N_A4 :=
      Subgroup.mem_sInf.mp (egA4_V4_le_normalClosure_K hf0) N_A4 ⟨hN_A4_norm, hK_le⟩
    have hfeq : (⟨fun _ => f 0, trivial⟩ : mooreSub (EG A4) 0) = ⟨f, trivial⟩ := by
      apply Subtype.ext
      funext i
      rcases i with ⟨i, hi⟩
      match i with
      | 0 => rfl
    rw [← hfeq]
    exact hf0_in

private lemma egA4_mooreNormClosAmb_1 : mooreNormClosAmb (EG A4) diagK 1 = ⊥ := by
  have hbot : (diagK.sub 1).subgroupOf (mooreSub (EG A4) 1) = ⊥ := by
    ext ⟨f, hf⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot]
    constructor
    · intro hfd
      have hsub : f ∈ subMooreSub (EG A4) diagK 1 := Subgroup.mem_inf.mpr ⟨hfd, hf⟩
      rw [egA4_subMooreSub_1, Subgroup.mem_bot] at hsub
      exact Subtype.ext hsub
    · intro h
      have h1 : f = 1 := congrArg Subtype.val h
      rw [h1]
      exact one_mem _
  unfold mooreNormClosAmb
  rw [hbot]
  have hbotN : (⊥ : Subgroup (mooreSub (EG A4) 1)).Normal := by
    constructor
    intro x hx g
    rw [Subgroup.mem_bot] at hx ⊢
    rw [hx, mul_one, mul_inv_cancel]
  have hnc : normalClosureSub (⊥ : Subgroup (mooreSub (EG A4) 1)) = ⊥ :=
    normalClosureSub_eq_self ⊥ hbotN
  rw [hnc, Subgroup.map_bot]

private lemma egA4_normClosQuotBoundaries_0 : normClosQuotBoundaries (EG A4) diagK 0 = ⊥ := by
  unfold normClosQuotBoundaries
  rw [egA4_mooreBoundaries_1, egA4_mooreNormClosAmb_1, bot_sup_eq]

private lemma egA4_normClosQuotCycles_0 (f : (EG A4).obj 1) :
    f ∈ normClosQuotCycles (EG A4) diagK 0 ↔ f 0 = 1 ∧ f 1 ∈ V4Sub := by
  rw [normClosQuotCycles, Subgroup.mem_inf, egA4_mooreSub_1, Subgroup.mem_comap,
    egA4_mooreNormClosAmb_0]
  rfl

private lemma egA4_simpNormClos_0_le (f : (EG A4).obj 0)
    (hf : f ∈ simpNormClos (EG A4) diagK 0) : f 0 ∈ V4Sub := by
  let V4_0 : Subgroup ((EG A4).obj 0) :=
    { carrier := { g | g 0 ∈ V4Sub }
      mul_mem' := fun {a b} ha hb => show a 0 * b 0 ∈ V4Sub from mul_mem ha hb
      one_mem' := one_mem V4Sub
      inv_mem' := fun {a} ha => show (a 0)⁻¹ ∈ V4Sub from inv_mem ha }
  have hV4_0_norm : V4_0.Normal := by
    constructor
    intro g hg a
    exact V4Sub_normal.conj_mem (g 0) hg (a 0)
  have hle : simpNormClos (EG A4) diagK 0 ≤ V4_0 := by
    refine sInf_le ⟨hV4_0_norm, ?_⟩
    rintro g ⟨_, hgK⟩
    exact hgK.1
  exact hle hf

private lemma egA4_V4prod_le_simpNormClos_1 (f : (EG A4).obj 1)
    (h0 : f 0 ∈ V4Sub) (h1 : f 1 ∈ V4Sub) :
    f ∈ simpNormClos (EG A4) diagK 1 := by
  refine Subgroup.mem_sInf.mpr ?_
  rintro N ⟨hN, hsub⟩
  let mk2 (a b : A4) : (EG A4).obj 1 := fun i => if i.val = 0 then a else b
  have hk_diag : mk2 ⟨C3.z0, true, false⟩ ⟨C3.z0, true, false⟩ ∈ N := by
    refine hsub ⟨fun i j => ?_, ⟨rfl, rfl⟩⟩
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl
  have hk_conj1 : mk2 ⟨C3.z0, true, false⟩ ⟨C3.z0, false, true⟩ ∈ N := by
    have hc := hN.conj_mem (mk2 ⟨C3.z0, true, false⟩ ⟨C3.z0, true, false⟩)
      hk_diag (mk2 1 ⟨C3.z1, false, false⟩)
    have heq : mk2 1 ⟨C3.z1, false, false⟩ *
        mk2 ⟨C3.z0, true, false⟩ ⟨C3.z0, true, false⟩ *
        (mk2 1 ⟨C3.z1, false, false⟩)⁻¹ =
        mk2 ⟨C3.z0, true, false⟩ ⟨C3.z0, false, true⟩ := by
      funext i; rcases i with ⟨i, hi⟩; match i with | 0 | 1 => rfl
    rwa [← heq]
  have hR_11 : mk2 1 ⟨C3.z0, true, true⟩ ∈ N := by
    have hm := mul_mem hk_diag hk_conj1
    have heq : mk2 ⟨C3.z0, true, false⟩ ⟨C3.z0, true, false⟩ *
        mk2 ⟨C3.z0, true, false⟩ ⟨C3.z0, false, true⟩ =
        mk2 1 ⟨C3.z0, true, true⟩ := by
      funext i; rcases i with ⟨i, hi⟩; match i with | 0 | 1 => rfl
    rwa [← heq]
  have hR_10 : mk2 1 ⟨C3.z0, true, false⟩ ∈ N := by
    have hc := hN.conj_mem (mk2 1 ⟨C3.z0, true, true⟩) hR_11
      (mk2 1 ⟨C3.z1, false, false⟩)
    have heq : mk2 1 ⟨C3.z1, false, false⟩ *
        mk2 1 ⟨C3.z0, true, true⟩ *
        (mk2 1 ⟨C3.z1, false, false⟩)⁻¹ =
        mk2 1 ⟨C3.z0, true, false⟩ := by
      funext i; rcases i with ⟨i, hi⟩; match i with | 0 | 1 => rfl
    rwa [← heq]
  have hR_01 : mk2 1 ⟨C3.z0, false, true⟩ ∈ N := by
    have hc := hN.conj_mem (mk2 1 ⟨C3.z0, true, true⟩) hR_11
      (mk2 1 ⟨C3.z2, false, false⟩)
    have heq : mk2 1 ⟨C3.z2, false, false⟩ *
        mk2 1 ⟨C3.z0, true, true⟩ *
        (mk2 1 ⟨C3.z2, false, false⟩)⁻¹ =
        mk2 1 ⟨C3.z0, false, true⟩ := by
      funext i; rcases i with ⟨i, hi⟩; match i with | 0 | 1 => rfl
    rwa [← heq]
  have hL_10 : mk2 ⟨C3.z0, true, false⟩ 1 ∈ N := by
    have hm := mul_mem hk_diag hR_10
    have heq : mk2 ⟨C3.z0, true, false⟩ ⟨C3.z0, true, false⟩ *
        mk2 1 ⟨C3.z0, true, false⟩ =
        mk2 ⟨C3.z0, true, false⟩ 1 := by
      funext i; rcases i with ⟨i, hi⟩; match i with | 0 | 1 => rfl
    rwa [← heq]
  have hL_01 : mk2 ⟨C3.z0, false, true⟩ 1 ∈ N := by
    have hc := hN.conj_mem (mk2 ⟨C3.z0, true, false⟩ 1) hL_10
      (mk2 ⟨C3.z1, false, false⟩ 1)
    have heq : mk2 ⟨C3.z1, false, false⟩ 1 *
        mk2 ⟨C3.z0, true, false⟩ 1 *
        (mk2 ⟨C3.z1, false, false⟩ 1)⁻¹ =
        mk2 ⟨C3.z0, false, true⟩ 1 := by
      funext i; rcases i with ⟨i, hi⟩; match i with | 0 | 1 => rfl
    rwa [← heq]
  have hL_11 : mk2 ⟨C3.z0, true, true⟩ 1 ∈ N := by
    have hc := hN.conj_mem (mk2 ⟨C3.z0, true, false⟩ 1) hL_10
      (mk2 ⟨C3.z2, false, false⟩ 1)
    have heq : mk2 ⟨C3.z2, false, false⟩ 1 *
        mk2 ⟨C3.z0, true, false⟩ 1 *
        (mk2 ⟨C3.z2, false, false⟩ 1)⁻¹ =
        mk2 ⟨C3.z0, true, true⟩ 1 := by
      funext i; rcases i with ⟨i, hi⟩; match i with | 0 | 1 => rfl
    rwa [← heq]
  have hmk11 : mk2 ⟨C3.z0, false, false⟩ 1 = 1 := by
    funext i; rcases i with ⟨i, hi⟩; match i with | 0 | 1 => rfl
  have hmk11R : mk2 1 ⟨C3.z0, false, false⟩ = 1 := by
    funext i; rcases i with ⟨i, hi⟩; match i with | 0 | 1 => rfl
  have hL : ∀ a ∈ V4Sub, mk2 a 1 ∈ N := by
    rintro ⟨r, x, y⟩ hr
    change r = C3.z0 at hr; subst hr
    cases x <;> cases y
    · rw [hmk11]; exact one_mem N
    · exact hL_01
    · exact hL_10
    · exact hL_11
  have hR : ∀ b ∈ V4Sub, mk2 1 b ∈ N := by
    rintro ⟨r, x, y⟩ hr
    change r = C3.z0 at hr; subst hr
    cases x <;> cases y
    · rw [hmk11R]; exact one_mem N
    · exact hR_01
    · exact hR_10
    · exact hR_11
  have hf_eq : f = mk2 (f 0) 1 * mk2 1 (f 1) := by
    funext i
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => exact (mul_one (f 0)).symm
    | 1 => exact (one_mul (f 1)).symm
  rw [hf_eq]
  exact mul_mem (hL (f 0) h0) (hR (f 1) h1)

private lemma counterexample_part4 :
    ∃ (G : SimpGroup) (H : SimpSubgroup G),
      (∃ (hN : ((relMooreBoundaries G H 0).subgroupOf (relMooreCycles G H 0)).Normal),
        letI := hN
        Nonempty
          ((relMooreCycles G H 0 ⧸
              (relMooreBoundaries G H 0).subgroupOf (relMooreCycles G H 0)) ≃ Fin 2)) ∧
      (∃ (hN : ((normClosQuotBoundaries G H 0).subgroupOf (normClosQuotCycles G H 0)).Normal),
        letI := hN
        Nonempty
          ((normClosQuotCycles G H 0 ⧸
              (normClosQuotBoundaries G H 0).subgroupOf (normClosQuotCycles G H 0)) ≃ Fin 4)) ∧
      (simpNormClosCycles G H 0 ≤ simpNormClosBoundaries G H 0) := by
  refine ⟨EG A4, diagK, ?_, ?_, ?_⟩
  · -- Part 4a: |π₁^rel(E(A₄), Δ(K))| = 2
    have hN := relMooreBoundaries_normal_in_relMooreCycles (EG A4) diagK 0
    refine ⟨hN, ?_⟩
    let B0 := (relMooreBoundaries (EG A4) diagK 0).subgroupOf (relMooreCycles (EG A4) diagK 0)
    have hB0_bot : B0 = ⊥ := by
      ext ⟨f, hf⟩
      simp only [B0, Subgroup.mem_subgroupOf, egA4_relMooreBoundaries_0, Subgroup.mem_bot]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    let toF2 : (relMooreCycles (EG A4) diagK 0 ⧸ B0) → Fin 2 :=
      Quotient.lift
        (fun x => if (x.val 1).x then ⟨1, by omega⟩ else ⟨0, by omega⟩)
        (fun a b hab => by
          have hab' : a⁻¹ * b ∈ B0 := QuotientGroup.leftRel_apply.mp hab
          rw [hB0_bot, Subgroup.mem_bot] at hab'
          have hEq : a = b := eq_of_inv_mul_eq_one hab'
          rw [hEq])
    let ofF2 : Fin 2 → (relMooreCycles (EG A4) diagK 0 ⧸ B0) := fun i =>
      QuotientGroup.mk
        ⟨fun j => if j.val = 0 then 1 else ⟨C3.z0, decide (i.val = 1), false⟩,
         (egA4_relMooreCycles_0 _).mpr ⟨rfl, ⟨rfl, rfl⟩⟩⟩
    refine ⟨⟨toF2, ofF2, ?_, ?_⟩⟩
    · intro q
      induction q using QuotientGroup.induction_on with
      | H x =>
        change QuotientGroup.mk _ = QuotientGroup.mk x
        rw [QuotientGroup.eq, hB0_bot, Subgroup.mem_bot]
        have hx := (egA4_relMooreCycles_0 x.val).mp x.property
        rcases h1 : x.val 1 with ⟨r, bx, by_⟩
        have hr : r = C3.z0 := by
          have := hx.2.1; rw [h1] at this; exact this
        have hby : by_ = false := by
          have := hx.2.2; rw [h1] at this; exact this
        subst hr; subst hby
        apply inv_mul_eq_one.mpr
        apply Subtype.ext
        funext j
        rcases j with ⟨j, hj⟩
        match j with
        | 0 => exact hx.1.symm
        | 1 =>
          change (⟨C3.z0, decide ((if (x.val 1).x then (⟨1, by omega⟩ : Fin 2)
              else ⟨0, by omega⟩).val = 1), false⟩ : A4) = x.val 1
          rw [h1]
          cases bx <;> rfl
    · intro i
      rcases i with ⟨i, hi⟩
      match i with
      | 0 | 1 => exact Fin.ext rfl
  · -- Part 4b: |H₁(N(E(A₄))/N)| = 4
    have hN : ((normClosQuotBoundaries (EG A4) diagK 0).subgroupOf
        (normClosQuotCycles (EG A4) diagK 0)).Normal := by
      constructor
      intro x hx g
      change x.val ∈ normClosQuotBoundaries (EG A4) diagK 0 at hx
      change g.val * x.val * g.val⁻¹ ∈ normClosQuotBoundaries (EG A4) diagK 0
      rw [egA4_normClosQuotBoundaries_0, Subgroup.mem_bot] at hx ⊢
      rw [hx, mul_one, mul_inv_cancel]
    refine ⟨hN, ?_⟩
    let B0 := (normClosQuotBoundaries (EG A4) diagK 0).subgroupOf
      (normClosQuotCycles (EG A4) diagK 0)
    have hB0_bot : B0 = ⊥ := by
      ext ⟨f, hf⟩
      simp only [B0, Subgroup.mem_subgroupOf, egA4_normClosQuotBoundaries_0, Subgroup.mem_bot]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    let toF4 : (normClosQuotCycles (EG A4) diagK 0 ⧸ B0) → Fin 4 :=
      Quotient.lift
        (fun x =>
          match (x.val 1).x, (x.val 1).y with
          | false, false => ⟨0, by omega⟩
          | true, false => ⟨1, by omega⟩
          | false, true => ⟨2, by omega⟩
          | true, true => ⟨3, by omega⟩)
        (fun a b hab => by
          have hab' : a⁻¹ * b ∈ B0 := QuotientGroup.leftRel_apply.mp hab
          rw [hB0_bot, Subgroup.mem_bot] at hab'
          have hEq : a = b := eq_of_inv_mul_eq_one hab'
          rw [hEq])
    let ofF4 : Fin 4 → (normClosQuotCycles (EG A4) diagK 0 ⧸ B0) := fun i =>
      QuotientGroup.mk
        ⟨fun j =>
          if j.val = 0 then 1
          else match i.val with
            | 0 => ⟨C3.z0, false, false⟩
            | 1 => ⟨C3.z0, true, false⟩
            | 2 => ⟨C3.z0, false, true⟩
            | _ => ⟨C3.z0, true, true⟩,
         (egA4_normClosQuotCycles_0 _).mpr ⟨rfl, by
           rcases i with ⟨i, hi⟩
           match i with
           | 0 | 1 | 2 | 3 => rfl⟩⟩
    refine ⟨⟨toF4, ofF4, ?_, ?_⟩⟩
    · intro q
      induction q using QuotientGroup.induction_on with
      | H x =>
        change QuotientGroup.mk _ = QuotientGroup.mk x
        rw [QuotientGroup.eq, hB0_bot, Subgroup.mem_bot]
        have hx := (egA4_normClosQuotCycles_0 x.val).mp x.property
        rcases h1 : x.val 1 with ⟨r, bx, by_⟩
        have hr : r = C3.z0 := by
          have := hx.2; rw [h1] at this; exact this
        subst hr
        apply inv_mul_eq_one.mpr
        apply Subtype.ext
        funext j
        rcases j with ⟨j, hj⟩
        match j with
        | 0 => exact hx.1.symm
        | 1 =>
          change (match (match (x.val 1).x, (x.val 1).y with
              | false, false => (⟨0, by omega⟩ : Fin 4)
              | true, false => ⟨1, by omega⟩
              | false, true => ⟨2, by omega⟩
              | true, true => ⟨3, by omega⟩).val with
              | 0 => (⟨C3.z0, false, false⟩ : A4)
              | 1 => ⟨C3.z0, true, false⟩
              | 2 => ⟨C3.z0, false, true⟩
              | _ => ⟨C3.z0, true, true⟩) = x.val 1
          rw [h1]
          cases bx <;> cases by_ <;> rfl
    · intro i
      rcases i with ⟨i, hi⟩
      match i with
      | 0 | 1 | 2 | 3 => exact Fin.ext rfl
  · -- Part 4c: H₁(N(E(A₄)/⟨⟨Δ(K)⟩⟩)) = 1
    intro f hf
    have hf0 : f 0 ∈ V4Sub := by
      have hm : (EG A4).face 0 (0 : Fin 1).succ f ∈ simpNormClos (EG A4) diagK 0 :=
        Subgroup.mem_iInf.mp hf.1 0
      exact egA4_simpNormClos_0_le _ hm
    have hf1 : f 1 ∈ V4Sub := by
      have hd0 : (EG A4).face 0 0 f ∈ simpNormClos (EG A4) diagK 0 := hf.2
      exact egA4_simpNormClos_0_le _ hd0
    exact Subgroup.mem_sup_right (egA4_V4prod_le_simpNormClos_1 f hf0 hf1)

end OMA.S_mo_242795

theorem OMA.solution : type_of% @OMA.S_mo_242795.main := by
  refine ⟨?_, ?_, ?_, OMA.S_mo_242795.counterexample_part4⟩
  · intro G n
    exact ⟨OMA.S_mo_242795.mooreBoundaries_le_mooreSub G n,
           OMA.S_mo_242795.mooreBoundaries_le_mooreCycles G n,
           OMA.S_mo_242795.mooreBoundaries_normal_in_mooreSub G n⟩
  · intro G H k
    exact ⟨OMA.S_mo_242795.relMooreBoundaries_le_relMooreCycles G H k,
           OMA.S_mo_242795.relMooreBoundaries_normal_in_relMooreCycles G H k,
           fun x hx => OMA.S_mo_242795.les_exact_at_H_G G H k x hx,
           fun x hx => OMA.S_mo_242795.les_exact_at_rel G H k x hx,
           fun y hy => OMA.S_mo_242795.les_exact_at_H_H G H k y hy⟩
  · intro G H hH
    refine ⟨fun n g hg => OMA.S_mo_242795.moore_exact_of_normal G H hH n g hg, fun k => ?_⟩
    have hcyc : OMA.S_mo_242795.normClosQuotCycles G H k =
        OMA.S_mo_242795.relMooreCycles G H k := by
      unfold OMA.S_mo_242795.normClosQuotCycles OMA.S_mo_242795.relMooreCycles
      rw [OMA.S_mo_242795.mooreNormClosAmb_eq_of_normal G H hH k]
    have hbd : OMA.S_mo_242795.normClosQuotBoundaries G H k =
        OMA.S_mo_242795.relMooreBoundaries G H k := by
      unfold OMA.S_mo_242795.normClosQuotBoundaries OMA.S_mo_242795.relMooreBoundaries
      rw [OMA.S_mo_242795.mooreNormClosAmb_eq_of_normal G H hH (k + 1)]
    exact ⟨hcyc, hbd, OMA.S_mo_242795.normal_quotient_iso G H hH k⟩
