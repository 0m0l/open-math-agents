import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H3_R3

-- Credit: @theSoenke
-- Level-9 flag certificate, mathematics layer: symbolic core for 9-vertex flags on 25 vertices, soundness of the
-- kernel evaluator of the parent reduction, and the final contradiction for the edge window [91, 92].
-- H1: the graph list of the parent contains every triangle-free graph on 9 vertices up to relabelling.
-- H2: one-time checks of the certificate tables (types, automorphism lists, lookup tables, cuts, edge rows).

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H3_R3_H4_R1

open private evalNat Cut2 TD nib dec3 bitg sqd wPN fld fi lk sumL allB packL permOK indOK chkSpec maskSpec bSpec eSpec mOf enc codeB flagsB flagsSpec planS stepSpec cutSpec edgeU edgeStep foldAcc autLoop noRows subLoop As1 planP1 planN1 chk1 msk1 scoreB1 step1 flagsM1 flags1 place1 KK1 As3 planP3 planN3 chk3 msk3 scoreB3 step3 flagsM3 flags3 place3 KK3 As5 planP5 planN5 chk5 msk5 scoreB5 step5 flagsM5 flags5 place5 KK5 As7 planP7 planN7 chk7 msk7 scoreB7 step7 flagsM7 flags7 cutB cutA cut7 edgeU7 place7B place7 KK7 ty1 ty3 ty5 ty7 sub1 sub3 sub5 sub7 BIG chkG gr TD.mk Cut2.pp Cut2.po Cut2.mu Cut2.rpos Cut2.rneg TD.sig TD.auts TD.t1 TD.vecs TD.cuts TD.eap TD.ean TD.ebp TD.ebn TD.rr2 from OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H3_R3
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H3_R3 (evalNat_eq)

section SymbolicBase
open Finset SimpleGraph
open scoped Classical


private noncomputable def bad25 (H : SimpleGraph (Fin 25)) (c : Fin 25 → Bool) : ℕ :=
  ∑ u : Fin 25, ∑ v : Fin 25, if H.Adj u v ∧ c u = c v then 1 else 0

private noncomputable def vol25 (H : SimpleGraph (Fin 25)) : ℕ :=
  ∑ u : Fin 25, ∑ v : Fin 25, if H.Adj u v then 1 else 0

private def wPair (a b : ℤ) : ℤ := a * b + (8 - a) * (8 - b)

private lemma wPair_symm (a b : ℤ) : wPair a b = wPair b a := by
  unfold wPair; ring

private lemma wPair_corner (a b : ℤ) (ha : a = 0 ∨ a = 8) (hb : b = 0 ∨ b = 8) :
    wPair a b = if (decide (a = 8)) = (decide (b = 8)) then 64 else 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private lemma wPair_affine (x y : ℤ) :
    8 * wPair x y = (8 - x) * wPair 0 y + x * wPair 8 y := by
  unfold wPair; ring

private noncomputable def cutQuad (H : SimpleGraph (Fin 25)) (p : Fin 25 → ℤ) : ℤ :=
  ∑ u : Fin 25, ∑ v : Fin 25, if H.Adj u v then wPair (p u) (p v) else 0

private lemma cutQuad_update_affine (H : SimpleGraph (Fin 25)) (p : Fin 25 → ℤ) (w : Fin 25) :
    8 * cutQuad H p =
      (8 - p w) * cutQuad H (Function.update p w 0) +
      p w * cutQuad H (Function.update p w 8) := by
  unfold cutQuad
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases huv : H.Adj u v
  · have hne : u ≠ v := H.ne_of_adj huv
    simp only [huv, ↓reduceIte]
    by_cases hu : u = w
    · subst hu
      have hv : v ≠ u := hne.symm
      simp only [Function.update_self, Function.update_of_ne hv]
      exact wPair_affine (p u) (p v)
    · by_cases hv : v = w
      · subst hv
        simp only [Function.update_self, Function.update_of_ne hu]
        rw [wPair_symm (p u) (p v), wPair_symm (p u) 0, wPair_symm (p u) 8]
        exact wPair_affine (p v) (p u)
      · simp only [Function.update_of_ne hu, Function.update_of_ne hv]
        ring
  · simp [huv]

private lemma prob_cut_ge_aux (B : ℕ) (H : SimpleGraph (Fin 25))
    (hbad : ∀ c : Fin 25 → Bool, B ≤ bad25 H c) :
    ∀ k : ℕ, ∀ p : Fin 25 → ℤ,
      (∀ v : Fin 25, 0 ≤ p v ∧ p v ≤ 8) →
      (∀ v : Fin 25, k ≤ v.val → p v = 0 ∨ p v = 8) →
      64 * (B : ℤ) ≤ cutQuad H p := by
  intro k
  induction k with
  | zero =>
    intro p _ h08
    let c : Fin 25 → Bool := fun v => decide (p v = 8)
    have hq : cutQuad H p = 64 * (bad25 H c : ℤ) := by
      unfold cutQuad bad25
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have hu := h08 u (Nat.zero_le _)
      have hv := h08 v (Nat.zero_le _)
      by_cases huv : H.Adj u v
      · simp only [huv, true_and, ↓reduceIte, c]
        rw [wPair_corner (p u) (p v) hu hv]
        split_ifs <;> norm_num
      · simp [huv]
    rw [hq]
    have hbc : (B : ℤ) ≤ (bad25 H c : ℤ) := by exact_mod_cast hbad c
    linarith
  | succ k ih =>
    intro p hbd h08
    by_cases hk : k < 25
    · let w : Fin 25 := ⟨k, hk⟩
      have hbd0 : ∀ v : Fin 25, 0 ≤ Function.update p w 0 v ∧ Function.update p w 0 v ≤ 8 := by
        intro v; by_cases hv : v = w
        · subst hv; simp
        · simp [Function.update_of_ne hv, hbd v]
      have hbd8 : ∀ v : Fin 25, 0 ≤ Function.update p w 8 v ∧ Function.update p w 8 v ≤ 8 := by
        intro v; by_cases hv : v = w
        · subst hv; simp
        · simp [Function.update_of_ne hv, hbd v]
      have h08_0 : ∀ v : Fin 25, k ≤ v.val →
          Function.update p w 0 v = 0 ∨ Function.update p w 0 v = 8 := by
        intro v hv
        by_cases hvw : v = w
        · subst hvw; simp
        · rw [Function.update_of_ne hvw]
          exact h08 v (by have : v.val ≠ k := fun h => hvw (Fin.ext h); omega)
      have h08_8 : ∀ v : Fin 25, k ≤ v.val →
          Function.update p w 8 v = 0 ∨ Function.update p w 8 v = 8 := by
        intro v hv
        by_cases hvw : v = w
        · subst hvw; simp
        · rw [Function.update_of_ne hvw]
          exact h08 v (by have : v.val ≠ k := fun h => hvw (Fin.ext h); omega)
      have hq0 := ih (Function.update p w 0) hbd0 h08_0
      have hq8 := ih (Function.update p w 8) hbd8 h08_8
      have haff := cutQuad_update_affine H p w
      have hw0 : 0 ≤ p w := (hbd w).1
      have hw8 : 0 ≤ 8 - p w := by linarith [(hbd w).2]
      have h1 : (8 - p w) * (64 * (B : ℤ)) ≤ (8 - p w) * cutQuad H (Function.update p w 0) :=
        mul_le_mul_of_nonneg_left hq0 hw8
      have h2 : p w * (64 * (B : ℤ)) ≤ p w * cutQuad H (Function.update p w 8) :=
        mul_le_mul_of_nonneg_left hq8 hw0
      linarith
    · exact ih p hbd (fun v hv => h08 v (by omega))

private lemma prob_cut_ge (B : ℕ) (H : SimpleGraph (Fin 25))
    (hbad : ∀ c : Fin 25 → Bool, B ≤ bad25 H c)
    (p : Fin 25 → ℤ) (hbd : ∀ v : Fin 25, 0 ≤ p v ∧ p v ≤ 8) :
    64 * (B : ℤ) ≤ cutQuad H p :=
  prob_cut_ge_aux B H hbad 25 p hbd (fun v hv => by omega)

/- Exact finite-n injective embedding splitting & lifting -/

private noncomputable def embSplitEquiv {N : ℕ} (m : ℕ) :
    (Fin (m + 1) ↪ Fin N) ≃
      (f : Fin m ↪ Fin N) × {x : Fin N // x ∉ Finset.univ.image f} where
  toFun g :=
    ⟨Fin.castSuccEmb.trans g,
     ⟨g (Fin.last m), by
       intro hx
       rcases mem_image.1 hx with ⟨i, _, hi⟩
       exact Fin.castSucc_ne_last i (g.injective hi)⟩⟩
  invFun p :=
    ⟨fun i => if h : i.val < m then p.1 ⟨i.val, h⟩ else p.2.1, by
      intro a b hab
      by_cases ha : a.val < m <;> by_cases hb : b.val < m
      · simp only [ha, hb, ↓reduceDIte] at hab
        have h' : (⟨a.val, ha⟩ : Fin m) = ⟨b.val, hb⟩ := p.1.injective hab
        exact Fin.ext (Fin.mk.inj h')
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact absurd (mem_image.2 ⟨⟨a.val, ha⟩, mem_univ _, hab⟩) p.2.2
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact absurd (mem_image.2 ⟨⟨b.val, hb⟩, mem_univ _, hab.symm⟩) p.2.2
      · have ha' := a.isLt; have hb' := b.isLt; exact Fin.ext (by omega)⟩
  left_inv g := by
    ext i
    by_cases hi : i.val < m
    · simp [hi]
    · have hi' := i.isLt
      have hlast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
      simp [hlast]
  right_inv p := by
    rcases p with ⟨f, ⟨x, hx⟩⟩
    refine Sigma.ext ?_ ?_
    · ext i; simp [i.isLt]
    · refine Subtype.heq_iff_coe_eq (fun y => ?_) |>.2 ?_
      · simp only [mem_image, mem_univ, true_and]
        refine not_congr ⟨?_, ?_⟩
        · rintro ⟨i, hi⟩; exact ⟨i, by simpa [i.isLt] using hi⟩
        · rintro ⟨i, hi⟩; exact ⟨i, by simpa [i.isLt] using hi⟩
      · simp

private lemma sum_emb_step {N m : ℕ} (_hm : m ≤ N) (F : (Fin m ↪ Fin N) → ℤ) :
    (∑ g : Fin (m + 1) ↪ Fin N, F (Fin.castSuccEmb.trans g)) =
      ((N - m : ℕ) : ℤ) * ∑ f : Fin m ↪ Fin N, F f := by
  have heq : (∑ g : Fin (m + 1) ↪ Fin N, F (Fin.castSuccEmb.trans g)) =
      ∑ p : (f : Fin m ↪ Fin N) × {x : Fin N // x ∉ Finset.univ.image f}, F p.1 :=
    Fintype.sum_equiv (embSplitEquiv m) _ (fun p => F p.1) (fun _ => rfl)
  rw [heq, Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  change (∑ _ : {x : Fin N // x ∉ Finset.univ.image f}, F f) = ((N - m : ℕ) : ℤ) * F f
  rw [sum_const, nsmul_eq_mul]
  congr 1
  have hcard : Fintype.card {x : Fin N // x ∉ Finset.univ.image f} = N - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, card_image_of_injective _ f.injective,
      card_univ, Fintype.card_fin, Fintype.card_fin]
  rw [card_univ, hcard]

private lemma sum_emb_extend {N m n : ℕ} (hmn : m ≤ n) (hn : n ≤ N)
    (F : (Fin m ↪ Fin N) → ℤ) :
    (∑ g : Fin n ↪ Fin N, F ((Fin.castLEEmb hmn).trans g)) =
      ((Nat.descFactorial (N - m) (n - m) : ℕ) : ℤ) * ∑ f : Fin m ↪ Fin N, F f := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, one_mul]
    refine sum_congr rfl fun g _ => ?_
    congr 1
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk
      simp only [Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, one_mul]
      refine sum_congr rfl fun g _ => ?_
      congr 1
    · have hle : m ≤ k := by omega
      have hcomp : ∀ g : Fin (k + 1) ↪ Fin N,
          (Fin.castLEEmb hmn).trans g =
            (Fin.castLEEmb hle).trans (Fin.castSuccEmb.trans g) := by
        intro g; ext i; rfl
      simp_rw [hcomp]
      rw [sum_emb_step (by omega) (fun f => F ((Fin.castLEEmb hle).trans f)),
        ih hle (by omega), ← mul_assoc]
      congr 1
      have hsub : k + 1 - m = (k - m) + 1 := by omega
      rw [hsub, Nat.descFactorial_succ]
      have hN : N - m - (k - m) = N - k := by omega
      rw [hN]
      push_cast; ring

private lemma sum_emb_symm (H : SimpleGraph (Fin 25)) (F : SimpleGraph (Fin 9) → ℤ) :
    (∑ g : Fin 9 ↪ Fin 25, ∑ σ : Equiv.Perm (Fin 9), F ((H.comap g).comap σ)) =
      362880 * ∑ g : Fin 9 ↪ Fin 25, F (H.comap g) := by
  rw [Finset.sum_comm]
  have hterm : ∀ σ : Equiv.Perm (Fin 9),
      (∑ g : Fin 9 ↪ Fin 25, F ((H.comap g).comap σ)) =
        ∑ g : Fin 9 ↪ Fin 25, F (H.comap g) := by
    intro σ
    let e : (Fin 9 ↪ Fin 25) ≃ (Fin 9 ↪ Fin 25) :=
      { toFun := fun g => σ.toEmbedding.trans g
        invFun := fun g => σ.symm.toEmbedding.trans g
        left_inv := fun g => by ext i; simp
        right_inv := fun g => by ext i; simp }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  simp_rw [hterm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/- Direct 7+2 embedding split (for both N=24 and N=9) -/

private noncomputable def emb9Split7 {N : ℕ} :
    (Fin 9 ↪ Fin N) ≃
      (r : Fin 7 ↪ Fin N) × (x : {x : Fin N // x ∉ Finset.univ.image r}) ×
        {y : Fin N // y ∈ ((Finset.univ.image r)ᶜ).erase x.1} where
  toFun g :=
    ⟨(Fin.castLEEmb (by decide : 7 ≤ 9)).trans g,
     ⟨g 7, by
       intro hx; rcases mem_image.1 hx with ⟨i, _, hi⟩
       have hi7 := i.isLt
       have := congrArg Fin.val (g.injective hi)
       simp only [Fin.castLEEmb_apply, Fin.val_castLE] at this
       omega⟩,
     ⟨g 8, by
       refine mem_erase.2 ⟨fun h => absurd (congrArg Fin.val (g.injective h)) (by decide),
         mem_compl.2 fun hx => ?_⟩
       rcases mem_image.1 hx with ⟨i, _, hi⟩
       have hi7 := i.isLt
       have := congrArg Fin.val (g.injective hi)
       simp only [Fin.castLEEmb_apply, Fin.val_castLE] at this
       omega⟩⟩
  invFun p :=
    ⟨fun i => if h : i.val < 7 then p.1 ⟨i.val, h⟩ else if i.val = 7 then p.2.1.1 else p.2.2.1, by
      intro a b hab
      have ha8 := a.isLt; have hb8 := b.isLt
      have hy_ne : p.2.2.1 ≠ p.2.1.1 := (mem_erase.1 p.2.2.2).1
      have hy_nr : p.2.2.1 ∉ Finset.univ.image p.1 := mem_compl.1 (mem_erase.1 p.2.2.2).2
      by_cases ha7 : a.val < 7 <;> by_cases hb7 : b.val < 7
      · simp only [ha7, hb7, ↓reduceDIte] at hab
        have h' : (⟨a.val, ha7⟩ : Fin 7) = ⟨b.val, hb7⟩ := p.1.injective hab
        exact Fin.ext (Fin.mk.inj h')
      · simp only [ha7, hb7, ↓reduceDIte] at hab
        split_ifs at hab
        · exact absurd (mem_image.2 ⟨⟨a.val, ha7⟩, mem_univ _, hab⟩) p.2.1.2
        · exact absurd (mem_image.2 ⟨⟨a.val, ha7⟩, mem_univ _, hab⟩) hy_nr
      · simp only [ha7, hb7, ↓reduceDIte] at hab
        split_ifs at hab
        · exact absurd (mem_image.2 ⟨⟨b.val, hb7⟩, mem_univ _, hab.symm⟩) p.2.1.2
        · exact absurd (mem_image.2 ⟨⟨b.val, hb7⟩, mem_univ _, hab.symm⟩) hy_nr
      · simp only [ha7, hb7, ↓reduceDIte] at hab
        by_cases hae : a.val = 7 <;> by_cases hbe : b.val = 7
        · exact Fin.ext (by omega)
        · simp only [hae, hbe, ↓reduceIte] at hab; exact absurd hab.symm hy_ne
        · simp only [hae, hbe, ↓reduceIte] at hab; exact absurd hab hy_ne
        · exact Fin.ext (by omega)⟩
  left_inv g := by
    ext i
    have hi8 := i.isLt
    by_cases hi7 : i.val < 7
    · simp [hi7]
    · by_cases hi7e : i.val = 7
      · have : i = 7 := Fin.ext hi7e
        simp [this]
      · have : i = 8 := Fin.ext (by omega)
        simp [this]
  right_inv p := by
    rcases p with ⟨r, ⟨x, hx⟩, ⟨y, hy⟩⟩
    refine Sigma.ext ?_ ?_
    · ext i; simp [i.isLt]
    · refine heq_of_eq (Sigma.ext ?_ ?_)
      · ext; simp
      · refine heq_of_eq ?_; ext; simp

private lemma emb9Split7_symm_i {N : ℕ} (r : Fin 7 ↪ Fin N)
    (x : {x : Fin N // x ∉ Finset.univ.image r})
    (y : {y : Fin N // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}) (i : Fin 7) :
    (emb9Split7.symm ⟨r, x, y⟩) ⟨i.val, by omega⟩ = r i := by
  simp [emb9Split7, i.isLt]

private lemma emb9Split7_symm_7 {N : ℕ} (r : Fin 7 ↪ Fin N)
    (x : {x : Fin N // x ∉ Finset.univ.image r})
    (y : {y : Fin N // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}) :
    (emb9Split7.symm ⟨r, x, y⟩) 7 = x.1 := by
  simp [emb9Split7]

private lemma emb9Split7_symm_8 {N : ℕ} (r : Fin 7 ↪ Fin N)
    (x : {x : Fin N // x ∉ Finset.univ.image r})
    (y : {y : Fin N // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}) :
    (emb9Split7.symm ⟨r, x, y⟩) 8 = y.1 := by
  simp [emb9Split7]

/- Term 2: cut7 (r=7 local probabilistic cuts with denominator 8) -/

private def matchesR (G : SimpleGraph (Fin 9)) (R : SimpleGraph (Fin 7)) : Prop :=
  ∀ i j : Fin 7, G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ R.Adj i j

private noncomputable def mask7 (G : SimpleGraph (Fin 9)) (v : Fin 9) : Fin 7 → Bool :=
  fun i => decide (G.Adj v ⟨i.val, by omega⟩)

private noncomputable def F_cut7 (B : ℕ) (R : SimpleGraph (Fin 7)) (P : Fin 7 → ℤ)
    (P_out : (Fin 7 → Bool) → ℤ) (G : SimpleGraph (Fin 9)) : ℤ :=
  if matchesR G R then
    (if G.Adj 7 8 then 306 * wPair (P_out (mask7 G 7)) (P_out (mask7 G 8)) else 0) +
    (∑ i : Fin 7, if G.Adj ⟨i.val, by omega⟩ 7 then 36 * wPair (P i) (P_out (mask7 G 7)) else 0) +
    (∑ i : Fin 7, ∑ j : Fin 7, if R.Adj i j then wPair (P i) (P j) else 0) - 64 * (B : ℤ)
  else 0

private lemma sum_cut7_nonneg (B : ℕ) (H : SimpleGraph (Fin 25))
    (hbad : ∀ c : Fin 25 → Bool, B ≤ bad25 H c)
    (R : SimpleGraph (Fin 7)) (P : Fin 7 → ℤ) (P_out : (Fin 7 → Bool) → ℤ)
    (hP : ∀ i : Fin 7, 0 ≤ P i ∧ P i ≤ 8)
    (hPo : ∀ m : Fin 7 → Bool, 0 ≤ P_out m ∧ P_out m ≤ 8) :
    0 ≤ ∑ g : Fin 9 ↪ Fin 25, F_cut7 B R P P_out (H.comap g) := by
  have hsp := Fintype.sum_equiv (emb9Split7 (N := 25))
    (fun g : Fin 9 ↪ Fin 25 => F_cut7 B R P P_out (H.comap g))
    (fun q => F_cut7 B R P P_out (H.comap (emb9Split7.symm q)))
    (fun g => by simp)
  rw [hsp, Fintype.sum_sigma]
  refine sum_nonneg fun r _ => ?_
  rw [Fintype.sum_sigma]
  by_cases hR : ∀ i j : Fin 7, H.Adj (r i) (r j) ↔ R.Adj i j
  · let p : Fin 25 → ℤ := fun v =>
      if h : ∃ i : Fin 7, r i = v then P h.choose else P_out (fun i => decide (H.Adj v (r i)))
    have hp_r : ∀ i : Fin 7, p (r i) = P i := by
      intro i
      have hex : ∃ j : Fin 7, r j = r i := ⟨i, rfl⟩
      simp only [p, hex, ↓reduceDIte]
      congr 1; exact r.injective hex.choose_spec
    have hp_out : ∀ v : Fin 25, v ∉ Finset.univ.image r →
        p v = P_out (fun i => decide (H.Adj v (r i))) := by
      intro v hv
      have hnex : ¬ ∃ i : Fin 7, r i = v := fun ⟨i, hi⟩ => hv (mem_image.2 ⟨i, mem_univ _, hi⟩)
      simp only [p, hnex, ↓reduceDIte]
    have hp_bd : ∀ v : Fin 25, 0 ≤ p v ∧ p v ≤ 8 := by
      intro v; by_cases hv : ∃ i : Fin 7, r i = v
      · simp only [p, hv, ↓reduceDIte]; exact hP _
      · simp only [p, hv, ↓reduceDIte]; exact hPo _
    have hq := prob_cut_ge B H hbad p hp_bd
    have hinner : ∀ (x : {x : Fin 25 // x ∉ Finset.univ.image r})
        (y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}),
        F_cut7 B R P P_out (H.comap (emb9Split7.symm ⟨r, x, y⟩)) =
          (if H.Adj x.1 y.1 then 306 * wPair (p x.1) (p y.1) else 0) +
          (∑ i : Fin 7, if H.Adj (r i) x.1 then 36 * wPair (p (r i)) (p x.1) else 0) +
          ((∑ i : Fin 7, ∑ j : Fin 7, if H.Adj (r i) (r j) then wPair (p (r i)) (p (r j)) else 0) - 64 * (B : ℤ)) := by
      intro x y
      have hy_nr : y.1 ∉ Finset.univ.image r := mem_compl.1 (mem_erase.1 y.2).2
      have hmR : matchesR (H.comap (emb9Split7.symm ⟨r, x, y⟩)) R := by
        intro i j; simp only [comap_adj, emb9Split7_symm_i]; exact hR i j
      have hm6 : mask7 (H.comap (emb9Split7.symm ⟨r, x, y⟩)) 7 = fun i => decide (H.Adj x.1 (r i)) := by
        ext i; simp only [mask7, comap_adj, emb9Split7_symm_7, emb9Split7_symm_i]
      have hm7 : mask7 (H.comap (emb9Split7.symm ⟨r, x, y⟩)) 8 = fun i => decide (H.Adj y.1 (r i)) := by
        ext i; simp only [mask7, comap_adj, emb9Split7_symm_8, emb9Split7_symm_i]
      unfold F_cut7
      simp only [hmR, ↓reduceIte, comap_adj, emb9Split7_symm_7, emb9Split7_symm_8, emb9Split7_symm_i,
        hm6, hm7]
      rw [← hp_out x.1 x.2, ← hp_out y.1 hy_nr]
      have hmid : (∑ i : Fin 7, if H.Adj (r i) x.1 then 36 * wPair (P i) (p x.1) else 0) =
          ∑ i : Fin 7, if H.Adj (r i) x.1 then 36 * wPair (p (r i)) (p x.1) else 0 :=
        sum_congr rfl fun i _ => by rw [hp_r i]
      have hrr : (∑ i : Fin 7, ∑ j : Fin 7, if R.Adj i j then wPair (P i) (P j) else 0) =
          ∑ i : Fin 7, ∑ j : Fin 7, if H.Adj (r i) (r j) then wPair (p (r i)) (p (r j)) else 0 :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hp_r i, hp_r j, ← hR i j]
      rw [hmid, hrr]; ring
    have hcard_r : (Finset.univ.image r).card = 7 := by
      rw [card_image_of_injective _ r.injective, card_univ, Fintype.card_fin]
    have hcard_rc : ((Finset.univ.image r)ᶜ).card = 18 := by
      rw [card_compl, Fintype.card_fin, hcard_r]
    have hcard_x : Fintype.card {x : Fin 25 // x ∉ Finset.univ.image r} = 18 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard_r, Fintype.card_fin]
    have hcard_y : ∀ x : {x : Fin 25 // x ∉ Finset.univ.image r},
        Fintype.card {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1} = 17 := by
      intro x
      rw [Fintype.card_coe, card_erase_of_mem (mem_compl.2 x.2), hcard_rc]
    have hrew : (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
        ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
          F_cut7 B R P P_out (H.comap (emb9Split7.symm ⟨r, x, y⟩))) =
        (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
          ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
            if H.Adj x.1 y.1 then 306 * wPair (p x.1) (p y.1) else 0) +
        (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
          ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
            ∑ i : Fin 7, if H.Adj (r i) x.1 then 36 * wPair (p (r i)) (p x.1) else 0) +
        (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
          ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
            ((∑ i : Fin 7, ∑ j : Fin 7, if H.Adj (r i) (r j) then wPair (p (r i)) (p (r j)) else 0) - 64 * (B : ℤ))) := by
      simp_rw [hinner, sum_add_distrib]
    rw [hrew]
    have hp1 : (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
        ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
          if H.Adj x.1 y.1 then 306 * wPair (p x.1) (p y.1) else 0) =
        306 * ∑ x ∈ (Finset.univ.image r)ᶜ, ∑ y ∈ (Finset.univ.image r)ᶜ,
          if H.Adj x y then wPair (p x) (p y) else 0 := by
      rw [mul_sum, ← Finset.sum_coe_sort (s := (Finset.univ.image r)ᶜ)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => by simp) _ _ fun x => ?_
      have hy_sum : (∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
          if H.Adj x.1 y.1 then 306 * wPair (p x.1) (p y.1) else 0) =
          ∑ y ∈ ((Finset.univ.image r)ᶜ).erase x.1,
            if H.Adj x.1 y then 306 * wPair (p x.1) (p y) else 0 := by
        rw [← Finset.sum_attach (((Finset.univ.image r)ᶜ).erase x.1)
          (fun y : Fin 25 => if H.Adj x.1 y then 306 * wPair (p x.1) (p y) else 0)]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y; simp
      rw [hy_sum, Finset.sum_erase_eq_sub (mem_compl.2 x.2)]
      simp only [SimpleGraph.irrefl, ↓reduceIte, sub_zero, mul_sum, Equiv.subtypeEquivRight_apply_coe]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    have hp2 : (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
        ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
          ∑ i : Fin 7, if H.Adj (r i) x.1 then 36 * wPair (p (r i)) (p x.1) else 0) =
        306 * ((∑ u ∈ Finset.univ.image r, ∑ v ∈ (Finset.univ.image r)ᶜ,
            if H.Adj u v then wPair (p u) (p v) else 0) +
          (∑ u ∈ (Finset.univ.image r)ᶜ, ∑ v ∈ Finset.univ.image r,
            if H.Adj u v then wPair (p u) (p v) else 0)) := by
      have h1 : (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
          ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
            ∑ i : Fin 7, if H.Adj (r i) x.1 then 36 * wPair (p (r i)) (p x.1) else 0) =
          612 * ∑ x ∈ (Finset.univ.image r)ᶜ, ∑ i : Fin 7,
            if H.Adj (r i) x then wPair (p (r i)) (p x) else 0 := by
        have hconst : ∀ x : {x : Fin 25 // x ∉ Finset.univ.image r},
            (∑ _ : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
              ∑ i : Fin 7, if H.Adj (r i) x.1 then 36 * wPair (p (r i)) (p x.1) else 0) =
            17 * ∑ i : Fin 7, if H.Adj (r i) x.1 then 36 * wPair (p (r i)) (p x.1) else 0 := by
          intro x
          rw [sum_const, nsmul_eq_mul]
          have hc : (Finset.univ : Finset {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}).card = 17 := by
            rw [Finset.card_univ]; convert hcard_y x
          rw [hc]; push_cast; rfl
        simp_rw [hconst]
        rw [← Finset.sum_coe_sort (s := (Finset.univ.image r)ᶜ), mul_sum]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => by simp) _ _ fun x => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [Equiv.subtypeEquivRight_apply_coe]
        split_ifs <;> ring
      rw [h1]
      have hsym1 : (∑ u ∈ Finset.univ.image r, ∑ v ∈ (Finset.univ.image r)ᶜ,
          if H.Adj u v then wPair (p u) (p v) else 0) =
          ∑ x ∈ (Finset.univ.image r)ᶜ, ∑ i : Fin 7,
            if H.Adj (r i) x then wPair (p (r i)) (p x) else 0 := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.sum_image (fun a _ b _ hab => r.injective hab)]
      have hsym2 : (∑ u ∈ (Finset.univ.image r)ᶜ, ∑ v ∈ Finset.univ.image r,
          if H.Adj u v then wPair (p u) (p v) else 0) =
          ∑ x ∈ (Finset.univ.image r)ᶜ, ∑ i : Fin 7,
            if H.Adj (r i) x then wPair (p (r i)) (p x) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.sum_image (fun a _ b _ hab => r.injective hab)]
        refine sum_congr rfl fun i _ => ?_
        by_cases hadj : H.Adj (r i) x
        · simp [hadj, (H.adj_comm _ _).1 hadj, wPair_symm]
        · have h2 : ¬ H.Adj x (r i) := fun h => hadj ((H.adj_comm _ _).1 h)
          simp [hadj, h2]
      rw [hsym1, hsym2]; ring
    have hp3 : (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
        ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
          ((∑ i : Fin 7, ∑ j : Fin 7, if H.Adj (r i) (r j) then wPair (p (r i)) (p (r j)) else 0) - 64 * (B : ℤ))) =
        306 * ((∑ u ∈ Finset.univ.image r, ∑ v ∈ Finset.univ.image r,
          if H.Adj u v then wPair (p u) (p v) else 0) - 64 * (B : ℤ)) := by
      have hconst1 : ∀ x : {x : Fin 25 // x ∉ Finset.univ.image r},
          (∑ _ : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
            ((∑ i : Fin 7, ∑ j : Fin 7, if H.Adj (r i) (r j) then wPair (p (r i)) (p (r j)) else 0) - 64 * (B : ℤ))) =
          17 * ((∑ i : Fin 7, ∑ j : Fin 7, if H.Adj (r i) (r j) then wPair (p (r i)) (p (r j)) else 0) - 64 * (B : ℤ)) := by
        intro x
        rw [sum_const, nsmul_eq_mul]
        have hc : (Finset.univ : Finset {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}).card = 17 := by
          rw [Finset.card_univ]; convert hcard_y x
        rw [hc]; norm_num
      simp_rw [hconst1]
      rw [sum_const, nsmul_eq_mul]
      have hcx : (Finset.univ : Finset {x : Fin 25 // x ∉ Finset.univ.image r}).card = 18 := by
        rw [Finset.card_univ]; convert hcard_x
      rw [hcx]
      have hrr : (∑ u ∈ Finset.univ.image r, ∑ v ∈ Finset.univ.image r,
          if H.Adj u v then wPair (p u) (p v) else 0) =
          ∑ i : Fin 7, ∑ j : Fin 7, if H.Adj (r i) (r j) then wPair (p (r i)) (p (r j)) else 0 := by
        rw [Finset.sum_image (fun a _ b _ hab => r.injective hab)]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_image (fun a _ b _ hab => r.injective hab)]
      rw [hrr]; push_cast; ring
    have hsplitQ : cutQuad H p =
        (∑ u ∈ Finset.univ.image r, ∑ v ∈ Finset.univ.image r,
          if H.Adj u v then wPair (p u) (p v) else 0) +
        (∑ u ∈ Finset.univ.image r, ∑ v ∈ (Finset.univ.image r)ᶜ,
          if H.Adj u v then wPair (p u) (p v) else 0) +
        (∑ u ∈ (Finset.univ.image r)ᶜ, ∑ v ∈ Finset.univ.image r,
          if H.Adj u v then wPair (p u) (p v) else 0) +
        (∑ u ∈ (Finset.univ.image r)ᶜ, ∑ v ∈ (Finset.univ.image r)ᶜ,
          if H.Adj u v then wPair (p u) (p v) else 0) := by
      unfold cutQuad
      have hu := (Finset.sum_add_sum_compl (Finset.univ.image r)
        (fun u => ∑ v : Fin 25, if H.Adj u v then wPair (p u) (p v) else 0)).symm
      rw [hu]
      have hv1 : ∀ u : Fin 25, (∑ v : Fin 25, if H.Adj u v then wPair (p u) (p v) else 0) =
          (∑ v ∈ Finset.univ.image r, if H.Adj u v then wPair (p u) (p v) else 0) +
          (∑ v ∈ (Finset.univ.image r)ᶜ, if H.Adj u v then wPair (p u) (p v) else 0) :=
        fun u => (Finset.sum_add_sum_compl (Finset.univ.image r) _).symm
      simp_rw [hv1, sum_add_distrib]; ring
    rw [hp1, hp2, hp3]
    linarith
  · refine le_of_eq (Eq.symm (sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_))
    have hnot : ¬ matchesR (H.comap (emb9Split7.symm ⟨r, x, y⟩)) R := by
      intro hm; apply hR; intro i j; simpa only [comap_adj, emb9Split7_symm_i] using hm i j
    simp [F_cut7, hnot]




/- Term 2b: r=7 root-conditioned edge bounds (`F_r7_eb`, `sum_r7_eb_nonneg`) -/

private noncomputable def F_r7_eb (R : SimpleGraph (Fin 7)) (a b : ℤ) (G : SimpleGraph (Fin 9)) : ℤ :=
  if matchesR G R then
    a * ((if G.Adj 7 8 then (306 : ℤ) else 0) +
         (∑ i : Fin 7, if G.Adj ⟨i.val, by omega⟩ 7 then (36 : ℤ) else 0) +
         (∑ i : Fin 7, ∑ j : Fin 7, if R.Adj i j then (1 : ℤ) else 0)) + b
  else 0

private lemma sum_r7_eb_nonneg (H : SimpleGraph (Fin 25)) (R : SimpleGraph (Fin 7)) (a b : ℤ)
    (hab : 0 ≤ a * (vol25 H : ℤ) + b) :
    0 ≤ ∑ g : Fin 9 ↪ Fin 25, F_r7_eb R a b (H.comap g) := by
  have hsp := Fintype.sum_equiv (emb9Split7 (N := 25))
    (fun g : Fin 9 ↪ Fin 25 => F_r7_eb R a b (H.comap g))
    (fun q => F_r7_eb R a b (H.comap (emb9Split7.symm q)))
    (fun g => by simp)
  rw [hsp, Fintype.sum_sigma]
  refine sum_nonneg fun r _ => ?_
  rw [Fintype.sum_sigma]
  by_cases hR : ∀ i j : Fin 7, H.Adj (r i) (r j) ↔ R.Adj i j
  · have hinner : ∀ (x : {x : Fin 25 // x ∉ Finset.univ.image r})
        (y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}),
        F_r7_eb R a b (H.comap (emb9Split7.symm ⟨r, x, y⟩)) =
          a * (if H.Adj x.1 y.1 then (306 : ℤ) else 0) +
          a * (∑ i : Fin 7, if H.Adj (r i) x.1 then (36 : ℤ) else 0) +
          (a * (∑ i : Fin 7, ∑ j : Fin 7, if H.Adj (r i) (r j) then (1 : ℤ) else 0) + b) := by
      intro x y
      have hmR : matchesR (H.comap (emb9Split7.symm ⟨r, x, y⟩)) R := by
        intro i j; simp only [comap_adj, emb9Split7_symm_i]; exact hR i j
      unfold F_r7_eb
      simp only [hmR, ↓reduceIte, comap_adj, emb9Split7_symm_7, emb9Split7_symm_8, emb9Split7_symm_i]
      have hrr : (∑ i : Fin 7, ∑ j : Fin 7, if R.Adj i j then (1 : ℤ) else 0) =
          ∑ i : Fin 7, ∑ j : Fin 7, if H.Adj (r i) (r j) then (1 : ℤ) else 0 :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← hR i j]
      rw [hrr]; ring
    have hcard_r : (Finset.univ.image r).card = 7 := by
      rw [card_image_of_injective _ r.injective, card_univ, Fintype.card_fin]
    have hcard_rc : ((Finset.univ.image r)ᶜ).card = 18 := by
      rw [card_compl, Fintype.card_fin, hcard_r]
    have hcard_x : Fintype.card {x : Fin 25 // x ∉ Finset.univ.image r} = 18 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard_r, Fintype.card_fin]
    have hcard_y : ∀ x : {x : Fin 25 // x ∉ Finset.univ.image r},
        Fintype.card {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1} = 17 := by
      intro x
      rw [Fintype.card_coe, card_erase_of_mem (mem_compl.2 x.2), hcard_rc]
    have hrew : (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
        ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
          F_r7_eb R a b (H.comap (emb9Split7.symm ⟨r, x, y⟩))) =
        (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
          ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
            a * (if H.Adj x.1 y.1 then (306 : ℤ) else 0)) +
        (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
          ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
            a * (∑ i : Fin 7, if H.Adj (r i) x.1 then (36 : ℤ) else 0)) +
        (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
          ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
            (a * (∑ i : Fin 7, ∑ j : Fin 7, if H.Adj (r i) (r j) then (1 : ℤ) else 0) + b)) := by
      simp_rw [hinner]
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
    rw [hrew]
    have hp1 : (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
        ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
          a * (if H.Adj x.1 y.1 then (306 : ℤ) else 0)) =
        306 * a * ∑ x ∈ (Finset.univ.image r)ᶜ, ∑ y ∈ (Finset.univ.image r)ᶜ,
          if H.Adj x y then (1 : ℤ) else 0 := by
      rw [mul_sum, ← Finset.sum_coe_sort (s := (Finset.univ.image r)ᶜ)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => by simp) _ _ fun x => ?_
      have hy_sum : (∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
          a * (if H.Adj x.1 y.1 then (306 : ℤ) else 0)) =
          ∑ y ∈ ((Finset.univ.image r)ᶜ).erase x.1,
            a * (if H.Adj x.1 y then (306 : ℤ) else 0) := by
        rw [← Finset.sum_attach (((Finset.univ.image r)ᶜ).erase x.1)
          (fun y : Fin 25 => a * (if H.Adj x.1 y then (306 : ℤ) else 0))]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y; simp
      rw [hy_sum, Finset.sum_erase_eq_sub (mem_compl.2 x.2)]
      simp only [SimpleGraph.irrefl, ↓reduceIte, mul_zero, sub_zero, mul_sum, Equiv.subtypeEquivRight_apply_coe]
      refine sum_congr rfl fun y _ => by split_ifs <;> ring
    have hp2 : (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
        ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
          a * (∑ i : Fin 7, if H.Adj (r i) x.1 then (36 : ℤ) else 0)) =
        306 * a * ((∑ u ∈ Finset.univ.image r, ∑ v ∈ (Finset.univ.image r)ᶜ,
            if H.Adj u v then (1 : ℤ) else 0) +
          (∑ u ∈ (Finset.univ.image r)ᶜ, ∑ v ∈ Finset.univ.image r,
            if H.Adj u v then (1 : ℤ) else 0)) := by
      have h1 : (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
          ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
            a * (∑ i : Fin 7, if H.Adj (r i) x.1 then (36 : ℤ) else 0)) =
          612 * a * ∑ x ∈ (Finset.univ.image r)ᶜ, ∑ i : Fin 7,
            if H.Adj (r i) x then (1 : ℤ) else 0 := by
        have hconst : ∀ x : {x : Fin 25 // x ∉ Finset.univ.image r},
            (∑ _ : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
              a * (∑ i : Fin 7, if H.Adj (r i) x.1 then (36 : ℤ) else 0)) =
            17 * (a * (∑ i : Fin 7, if H.Adj (r i) x.1 then (36 : ℤ) else 0)) := by
          intro x
          rw [sum_const, nsmul_eq_mul]
          have hc : (Finset.univ : Finset {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}).card = 17 := by
            rw [Finset.card_univ]; convert hcard_y x
          rw [hc]; push_cast; rfl
        simp_rw [hconst]
        rw [← Finset.sum_coe_sort (s := (Finset.univ.image r)ᶜ), mul_sum]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => by simp) _ _ fun x => ?_
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [Equiv.subtypeEquivRight_apply_coe]
        split_ifs <;> ring
      rw [h1]
      have hsym1 : (∑ u ∈ Finset.univ.image r, ∑ v ∈ (Finset.univ.image r)ᶜ,
          if H.Adj u v then (1 : ℤ) else 0) =
          ∑ x ∈ (Finset.univ.image r)ᶜ, ∑ i : Fin 7,
            if H.Adj (r i) x then (1 : ℤ) else 0 := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.sum_image (fun a _ b _ hab => r.injective hab)]
      have hsym2 : (∑ u ∈ (Finset.univ.image r)ᶜ, ∑ v ∈ Finset.univ.image r,
          if H.Adj u v then (1 : ℤ) else 0) =
          ∑ x ∈ (Finset.univ.image r)ᶜ, ∑ i : Fin 7,
            if H.Adj (r i) x then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.sum_image (fun a _ b _ hab => r.injective hab)]
        refine sum_congr rfl fun i _ => ?_
        by_cases hadj : H.Adj (r i) x
        · simp [hadj, (H.adj_comm _ _).1 hadj]
        · have h2 : ¬ H.Adj x (r i) := fun h => hadj ((H.adj_comm _ _).1 h)
          simp [hadj, h2]
      rw [hsym1, hsym2]; ring
    have hp3 : (∑ x : {x : Fin 25 // x ∉ Finset.univ.image r},
        ∑ y : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
          (a * (∑ i : Fin 7, ∑ j : Fin 7, if H.Adj (r i) (r j) then (1 : ℤ) else 0) + b)) =
        306 * (a * (∑ u ∈ Finset.univ.image r, ∑ v ∈ Finset.univ.image r,
          if H.Adj u v then (1 : ℤ) else 0) + b) := by
      have hconst1 : ∀ x : {x : Fin 25 // x ∉ Finset.univ.image r},
          (∑ _ : {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1},
            (a * (∑ i : Fin 7, ∑ j : Fin 7, if H.Adj (r i) (r j) then (1 : ℤ) else 0) + b)) =
          17 * (a * (∑ i : Fin 7, ∑ j : Fin 7, if H.Adj (r i) (r j) then (1 : ℤ) else 0) + b) := by
        intro x
        rw [sum_const, nsmul_eq_mul]
        have hc : (Finset.univ : Finset {y : Fin 25 // y ∈ ((Finset.univ.image r)ᶜ).erase x.1}).card = 17 := by
          rw [Finset.card_univ]; convert hcard_y x
        rw [hc]; norm_num
      simp_rw [hconst1]
      rw [sum_const, nsmul_eq_mul]
      have hcx : (Finset.univ : Finset {x : Fin 25 // x ∉ Finset.univ.image r}).card = 18 := by
        rw [Finset.card_univ]; convert hcard_x
      rw [hcx]
      have hrr : (∑ u ∈ Finset.univ.image r, ∑ v ∈ Finset.univ.image r,
          if H.Adj u v then (1 : ℤ) else 0) =
          ∑ i : Fin 7, ∑ j : Fin 7, if H.Adj (r i) (r j) then (1 : ℤ) else 0 := by
        rw [Finset.sum_image (fun a _ b _ hab => r.injective hab)]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_image (fun a _ b _ hab => r.injective hab)]
      rw [hrr]; push_cast; ring
    have hsplitV : (vol25 H : ℤ) =
        (∑ u ∈ Finset.univ.image r, ∑ v ∈ Finset.univ.image r,
          if H.Adj u v then (1 : ℤ) else 0) +
        (∑ u ∈ Finset.univ.image r, ∑ v ∈ (Finset.univ.image r)ᶜ,
          if H.Adj u v then (1 : ℤ) else 0) +
        (∑ u ∈ (Finset.univ.image r)ᶜ, ∑ v ∈ Finset.univ.image r,
          if H.Adj u v then (1 : ℤ) else 0) +
        (∑ u ∈ (Finset.univ.image r)ᶜ, ∑ v ∈ (Finset.univ.image r)ᶜ,
          if H.Adj u v then (1 : ℤ) else 0) := by
      have hvc : (vol25 H : ℤ) = ∑ u : Fin 25, ∑ v : Fin 25, if H.Adj u v then (1 : ℤ) else 0 := by
        unfold vol25; push_cast; rfl
      rw [hvc]
      have hu := (Finset.sum_add_sum_compl (Finset.univ.image r)
        (fun u => ∑ v : Fin 25, if H.Adj u v then (1 : ℤ) else 0)).symm
      rw [hu]
      have hv1 : ∀ u : Fin 25, (∑ v : Fin 25, if H.Adj u v then (1 : ℤ) else 0) =
          (∑ v ∈ Finset.univ.image r, if H.Adj u v then (1 : ℤ) else 0) +
          (∑ v ∈ (Finset.univ.image r)ᶜ, if H.Adj u v then (1 : ℤ) else 0) :=
        fun u => (Finset.sum_add_sum_compl (Finset.univ.image r) _).symm
      simp_rw [hv1, sum_add_distrib]; ring
    rw [hp1, hp2, hp3]
    have heq : 306 * a * (∑ x ∈ (Finset.univ.image r)ᶜ, ∑ y ∈ (Finset.univ.image r)ᶜ, if H.Adj x y then (1 : ℤ) else 0) +
        306 * a * ((∑ u ∈ Finset.univ.image r, ∑ v ∈ (Finset.univ.image r)ᶜ, if H.Adj u v then (1 : ℤ) else 0) +
          (∑ u ∈ (Finset.univ.image r)ᶜ, ∑ v ∈ Finset.univ.image r, if H.Adj u v then (1 : ℤ) else 0)) +
        306 * (a * (∑ u ∈ Finset.univ.image r, ∑ v ∈ Finset.univ.image r, if H.Adj u v then (1 : ℤ) else 0) + b) =
        306 * (a * (vol25 H : ℤ) + b) := by rw [hsplitV]; ring
    rw [heq]
    linarith
  · refine le_of_eq (Eq.symm (sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_))
    have hnot : ¬ matchesR (H.comap (emb9Split7.symm ⟨r, x, y⟩)) R := by
      intro hm; apply hR; intro i j; simpa only [comap_adj, emb9Split7_symm_i] using hm i j
    simp [F_r7_eb, hnot]

private def I_set (s d : ℕ) : Finset (Fin 9) :=
  univ.filter (fun i : Fin 9 => s ≤ i.val ∧ i.val < s + d)

private def J_set (s d t : ℕ) : Finset (Fin 9) :=
  univ.filter (fun i : Fin 9 =>
    (s ≤ i.val ∧ i.val < s + t) ∨ (s + d ≤ i.val ∧ i.val < s + 2 * d - t))

private def R_set (s : ℕ) : Finset (Fin 9) :=
  univ.filter (fun i : Fin 9 => s ≤ i.val)

private def cCoeff (d t : ℕ) : ℤ :=
  ((Nat.choose d t * Nat.descFactorial d t * Nat.descFactorial (16 + d) (d - t) : ℕ) : ℤ)

private def wCoeff (d t : ℕ) : ℤ :=
  ((Nat.factorial d * Nat.factorial d * Nat.factorial t * Nat.descFactorial (16 + d) (d - t) : ℕ) : ℤ)

private lemma set_cards_ok :
    ∀ d : Fin 5, ∀ t : Fin 5, t.val ≤ d.val →
      let s := 9 - 2 * d.val
      (I_set s d.val).card = d.val ∧
      (J_set s d.val t.val).card = d.val ∧
      (I_set s d.val ∩ J_set s d.val t.val).card = t.val ∧
      (I_set s d.val \ J_set s d.val t.val).card = d.val - t.val ∧
      (J_set s d.val t.val \ I_set s d.val).card = d.val - t.val ∧
      (R_set s \ (I_set s d.val ∪ J_set s d.val t.val)).card = t.val := by
  decide +kernel

private lemma coeff_cancel_25 :
    ∀ d : Fin 5, ∀ t : Fin 5, t.val ≤ d.val →
      cCoeff d.val t.val *
        ((Nat.factorial t.val * Nat.factorial (d.val - t.val) * Nat.factorial (d.val - t.val) *
          Nat.descFactorial (16 + t.val) t.val : ℕ) : ℤ) =
      ((Nat.factorial d.val * Nat.factorial d.val * Nat.descFactorial (16 + d.val) d.val : ℕ) : ℤ) := by
  decide +kernel

private lemma coeff_cancel_8 :
    ∀ d : Fin 5, ∀ t : Fin 5, t.val ≤ d.val →
      cCoeff d.val t.val *
        ((Nat.factorial t.val * Nat.factorial (d.val - t.val) * Nat.factorial (d.val - t.val) *
          Nat.descFactorial t.val t.val : ℕ) : ℤ) =
      wCoeff d.val t.val := by
  decide +kernel

private lemma fiber_card_4piece {N s d t : ℕ} (hsd : s + 2 * d = 9) (h9N : 9 ≤ N) (htd : t ≤ d)
    (r : Fin s ↪ Fin N) (A B : Finset (Fin N))
    (hA : A ∈ ((Finset.univ.image r)ᶜ).powersetCard d)
    (hB : B ∈ ((Finset.univ.image r)ᶜ).powersetCard d)
    (hAB : (A ∩ B).card = t) :
    ((univ : Finset (Fin 9 ↪ Fin N)).filter (fun g : Fin 9 ↪ Fin N =>
        (∀ i : Fin s, g ⟨i.val, by omega⟩ = r i) ∧
        (I_set s d).image g = A ∧ (J_set s d t).image g = B)).card =
      Nat.factorial t * Nat.factorial (d - t) * Nat.factorial (d - t) *
        Nat.descFactorial (N - 9 + t) t := by
  have hd5 : d < 5 := by omega
  have ht5 : t < 5 := by omega
  have hs_eq : s = 9 - 2 * d := by omega
  have hcards := set_cards_ok ⟨d, hd5⟩ ⟨t, ht5⟩ htd
  simp only [← hs_eq] at hcards
  obtain ⟨hIc, hJc, hD1c, hD2c, hD3c, hD4c⟩ := hcards
  let S_r : Finset (Fin N) := (Finset.univ.image r)ᶜ
  have hAs : A ⊆ S_r := (mem_powersetCard.1 hA).1
  have hAc : A.card = d := (mem_powersetCard.1 hA).2
  have hBs : B ⊆ S_r := (mem_powersetCard.1 hB).1
  have hBc : B.card = d := (mem_powersetCard.1 hB).2
  let D1 := I_set s d ∩ J_set s d t
  let D2 := I_set s d \ J_set s d t
  let D3 := J_set s d t \ I_set s d
  let D4 := R_set s \ (I_set s d ∪ J_set s d t)
  let C1 := A ∩ B
  let C2 := A \ B
  let C3 := B \ A
  let C4 := S_r \ (A ∪ B)
  have hC1c : C1.card = t := hAB
  have hC2c : C2.card = d - t := by
    change (A \ B).card = d - t
    have := card_sdiff_add_card_inter A B; omega
  have hC3c : C3.card = d - t := by
    change (B \ A).card = d - t
    have := card_sdiff_add_card_inter B A; rw [inter_comm] at this; omega
  have hABu : (A ∪ B).card = 2 * d - t := by
    have := card_union_add_card_inter A B; omega
  have hSr_c : S_r.card = N - s := by
    simp only [S_r, card_compl, Fintype.card_fin, card_image_of_injective _ r.injective, card_univ]
  have hC4c : C4.card = N - 9 + t := by
    change (S_r \ (A ∪ B)).card = N - 9 + t
    have hsub : A ∪ B ⊆ S_r := union_subset hAs hBs
    have := card_sdiff_add_card_eq_card hsub
    omega
  let Fib : Finset (Fin 9 ↪ Fin N) :=
    (univ : Finset (Fin 9 ↪ Fin N)).filter (fun g : Fin 9 ↪ Fin N =>
      (∀ i : Fin s, g ⟨i.val, by omega⟩ = r i) ∧
      (I_set s d).image g = A ∧ (J_set s d t).image g = B)
  -- Explicit Equiv between {g // g ∈ Fib} and (D1 ↪ C1) × (D2 ↪ C2) × (D3 ↪ C3) × (D4 ↪ C4)
  let e : {g : Fin 9 ↪ Fin N // g ∈ Fib} ≃
      (↥D1 ↪ ↥C1) × (↥D2 ↪ ↥C2) × (↥D3 ↪ ↥C3) × (↥D4 ↪ ↥C4) :=
    { toFun := fun ⟨g, hg⟩ =>
        have hg' := (mem_filter.1 hg).2
        have hgr := hg'.1
        have hgI := hg'.2.1
        have hgJ := hg'.2.2
        have hmem1 : ∀ x : ↥D1, g x.1 ∈ C1 := fun ⟨x, hx⟩ => by
          rcases mem_inter.1 hx with ⟨hxI, hxJ⟩
          exact mem_inter.2 ⟨hgI ▸ mem_image_of_mem g hxI, hgJ ▸ mem_image_of_mem g hxJ⟩
        have hmem2 : ∀ x : ↥D2, g x.1 ∈ C2 := fun ⟨x, hx⟩ => by
          rcases mem_sdiff.1 hx with ⟨hxI, hxJ⟩
          refine mem_sdiff.2 ⟨hgI ▸ mem_image_of_mem g hxI, fun hB' => hxJ ?_⟩
          rw [← hgJ] at hB'; rcases mem_image.1 hB' with ⟨y, hyJ, hyx⟩
          have hxy : y = x := g.injective hyx; exact hxy ▸ hyJ
        have hmem3 : ∀ x : ↥D3, g x.1 ∈ C3 := fun ⟨x, hx⟩ => by
          rcases mem_sdiff.1 hx with ⟨hxJ, hxI⟩
          refine mem_sdiff.2 ⟨hgJ ▸ mem_image_of_mem g hxJ, fun hA' => hxI ?_⟩
          rw [← hgI] at hA'; rcases mem_image.1 hA' with ⟨y, hyI, hyx⟩
          have hxy : y = x := g.injective hyx; exact hxy ▸ hyI
        have hmem4 : ∀ x : ↥D4, g x.1 ∈ C4 := fun ⟨x, hx⟩ => by
          rcases mem_sdiff.1 hx with ⟨hxR, hxIJ⟩
          have hxs : s ≤ x.val := (mem_filter.1 hxR).2
          refine mem_sdiff.2 ⟨mem_compl.2 fun hmr => ?_, fun hu => hxIJ ?_⟩
          · rcases mem_image.1 hmr with ⟨i, _, hi⟩
            rw [← hgr i] at hi
            have hval := congrArg Fin.val (g.injective hi)
            simp only at hval
            have hi' := i.isLt; omega
          · rcases mem_union.1 hu with hA' | hB'
            · rw [← hgI] at hA'; rcases mem_image.1 hA' with ⟨y, hyI, hyx⟩
              have hxy : y = x := g.injective hyx; exact mem_union_left _ (hxy ▸ hyI)
            · rw [← hgJ] at hB'; rcases mem_image.1 hB' with ⟨y, hyJ, hyx⟩
              have hxy : y = x := g.injective hyx; exact mem_union_right _ (hxy ▸ hyJ)
        (⟨fun x => ⟨g x.1, hmem1 x⟩, fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h))⟩,
         ⟨fun x => ⟨g x.1, hmem2 x⟩, fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h))⟩,
         ⟨fun x => ⟨g x.1, hmem3 x⟩, fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h))⟩,
         ⟨fun x => ⟨g x.1, hmem4 x⟩, fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h))⟩)
      invFun := fun ⟨f1, f2, f3, f4⟩ =>
        let fn : Fin 9 → Fin N := fun x =>
          if h0 : x.val < s then r ⟨x.val, h0⟩
          else if h1 : x ∈ D1 then (f1 ⟨x, h1⟩).1
          else if h2 : x ∈ D2 then (f2 ⟨x, h2⟩).1
          else if h3 : x ∈ D3 then (f3 ⟨x, h3⟩).1
          else (f4 ⟨x, mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, by omega⟩, fun hu => by
            rcases mem_union.1 hu with hI | hJ
            · by_cases hJ' : x ∈ J_set s d t
              · exact h1 (mem_inter.2 ⟨hI, hJ'⟩)
              · exact h2 (mem_sdiff.2 ⟨hI, hJ'⟩)
            · by_cases hI' : x ∈ I_set s d
              · exact h1 (mem_inter.2 ⟨hI', hJ⟩)
              · exact h3 (mem_sdiff.2 ⟨hJ, hI'⟩)⟩⟩).1
        have hfn_r : ∀ x : Fin 9, (h0 : x.val < s) → fn x ∈ Finset.univ.image r := fun x h0 => by
          simp only [fn, h0, ↓reduceDIte]; exact mem_image_of_mem r (mem_univ _)
        have hfn_1 : ∀ x : Fin 9, ¬ x.val < s → (h1 : x ∈ D1) → fn x ∈ C1 := fun x h0 h1 => by
          simp only [fn, h0, h1, ↓reduceDIte]; exact (f1 ⟨x, h1⟩).2
        have hfn_2 : ∀ x : Fin 9, ¬ x.val < s → x ∉ D1 → (h2 : x ∈ D2) → fn x ∈ C2 := fun x h0 h1 h2 => by
          simp only [fn, h0, h1, h2, ↓reduceDIte]; exact (f2 ⟨x, h2⟩).2
        have hfn_3 : ∀ x : Fin 9, ¬ x.val < s → x ∉ D1 → x ∉ D2 → (h3 : x ∈ D3) → fn x ∈ C3 := fun x h0 h1 h2 h3 => by
          simp only [fn, h0, h1, h2, h3, ↓reduceDIte]; exact (f3 ⟨x, h3⟩).2
        have hfn_4 : ∀ x : Fin 9, ¬ x.val < s → x ∉ D1 → x ∉ D2 → x ∉ D3 → fn x ∈ C4 := fun x h0 h1 h2 h3 => by
          simp only [fn, h0, h1, h2, h3, ↓reduceDIte]; exact (f4 _).2
        -- Pairwise disjointness of the 5 codomains: univ.image r, C1, C2, C3, C4
        have hdisj : ∀ y : Fin N,
            (y ∈ C1 → y ∉ Finset.univ.image r) ∧
            (y ∈ C2 → y ∉ Finset.univ.image r ∧ y ∉ C1) ∧
            (y ∈ C3 → y ∉ Finset.univ.image r ∧ y ∉ C1 ∧ y ∉ C2) ∧
            (y ∈ C4 → y ∉ Finset.univ.image r ∧ y ∉ C1 ∧ y ∉ C2 ∧ y ∉ C3) := fun y =>
          ⟨fun h => mem_compl.1 (hAs (mem_inter.1 h).1),
           fun h => ⟨mem_compl.1 (hAs (mem_sdiff.1 h).1), fun h1 => (mem_sdiff.1 h).2 (mem_inter.1 h1).2⟩,
           fun h => ⟨mem_compl.1 (hBs (mem_sdiff.1 h).1), fun h1 => (mem_sdiff.1 h).2 (mem_inter.1 h1).1,
             fun h2 => (mem_sdiff.1 h).2 (mem_sdiff.1 h2).1⟩,
           fun h => ⟨mem_compl.1 (mem_sdiff.1 h).1,
             fun h1 => (mem_sdiff.1 h).2 (mem_union_left _ (mem_inter.1 h1).1),
             fun h2 => (mem_sdiff.1 h).2 (mem_union_left _ (mem_sdiff.1 h2).1),
             fun h3 => (mem_sdiff.1 h).2 (mem_union_right _ (mem_sdiff.1 h3).1)⟩⟩
        have hinj : Function.Injective fn := by
          intro a b hab
          by_cases ha0 : a.val < s <;> by_cases hb0 : b.val < s
          · simp only [fn, ha0, hb0, ↓reduceDIte] at hab
            exact Fin.ext (Fin.mk.inj (r.injective hab))
          · exfalso
            have har := hfn_r a ha0
            by_cases hb1 : b ∈ D1
            · exact (hdisj (fn b)).1 (hfn_1 b hb0 hb1) (hab ▸ har)
            · by_cases hb2 : b ∈ D2
              · exact ((hdisj (fn b)).2.1 (hfn_2 b hb0 hb1 hb2)).1 (hab ▸ har)
              · by_cases hb3 : b ∈ D3
                · exact ((hdisj (fn b)).2.2.1 (hfn_3 b hb0 hb1 hb2 hb3)).1 (hab ▸ har)
                · exact ((hdisj (fn b)).2.2.2 (hfn_4 b hb0 hb1 hb2 hb3)).1 (hab ▸ har)
          · exfalso
            have hbr := hfn_r b hb0
            by_cases ha1 : a ∈ D1
            · exact (hdisj (fn a)).1 (hfn_1 a ha0 ha1) (hab.symm ▸ hbr)
            · by_cases ha2 : a ∈ D2
              · exact ((hdisj (fn a)).2.1 (hfn_2 a ha0 ha1 ha2)).1 (hab.symm ▸ hbr)
              · by_cases ha3 : a ∈ D3
                · exact ((hdisj (fn a)).2.2.1 (hfn_3 a ha0 ha1 ha2 ha3)).1 (hab.symm ▸ hbr)
                · exact ((hdisj (fn a)).2.2.2 (hfn_4 a ha0 ha1 ha2 ha3)).1 (hab.symm ▸ hbr)
          · by_cases ha1 : a ∈ D1 <;> by_cases hb1 : b ∈ D1
            · simp only [fn, ha0, hb0, ha1, hb1, ↓reduceDIte] at hab
              exact congrArg Subtype.val (f1.injective (Subtype.ext hab))
            · exfalso
              have ha' := hfn_1 a ha0 ha1
              by_cases hb2 : b ∈ D2
              · exact ((hdisj (fn b)).2.1 (hfn_2 b hb0 hb1 hb2)).2 (hab ▸ ha')
              · by_cases hb3 : b ∈ D3
                · exact ((hdisj (fn b)).2.2.1 (hfn_3 b hb0 hb1 hb2 hb3)).2.1 (hab ▸ ha')
                · exact ((hdisj (fn b)).2.2.2 (hfn_4 b hb0 hb1 hb2 hb3)).2.1 (hab ▸ ha')
            · exfalso
              have hb' := hfn_1 b hb0 hb1
              by_cases ha2 : a ∈ D2
              · exact ((hdisj (fn a)).2.1 (hfn_2 a ha0 ha1 ha2)).2 (hab.symm ▸ hb')
              · by_cases ha3 : a ∈ D3
                · exact ((hdisj (fn a)).2.2.1 (hfn_3 a ha0 ha1 ha2 ha3)).2.1 (hab.symm ▸ hb')
                · exact ((hdisj (fn a)).2.2.2 (hfn_4 a ha0 ha1 ha2 ha3)).2.1 (hab.symm ▸ hb')
            · by_cases ha2 : a ∈ D2 <;> by_cases hb2 : b ∈ D2
              · simp only [fn, ha0, hb0, ha1, hb1, ha2, hb2, ↓reduceDIte] at hab
                exact congrArg Subtype.val (f2.injective (Subtype.ext hab))
              · exfalso
                have ha' := hfn_2 a ha0 ha1 ha2
                by_cases hb3 : b ∈ D3
                · exact ((hdisj (fn b)).2.2.1 (hfn_3 b hb0 hb1 hb2 hb3)).2.2 (hab ▸ ha')
                · exact ((hdisj (fn b)).2.2.2 (hfn_4 b hb0 hb1 hb2 hb3)).2.2.1 (hab ▸ ha')
              · exfalso
                have hb' := hfn_2 b hb0 hb1 hb2
                by_cases ha3 : a ∈ D3
                · exact ((hdisj (fn a)).2.2.1 (hfn_3 a ha0 ha1 ha2 ha3)).2.2 (hab.symm ▸ hb')
                · exact ((hdisj (fn a)).2.2.2 (hfn_4 a ha0 ha1 ha2 ha3)).2.2.1 (hab.symm ▸ hb')
              · by_cases ha3 : a ∈ D3 <;> by_cases hb3 : b ∈ D3
                · simp only [fn, ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3, ↓reduceDIte] at hab
                  exact congrArg Subtype.val (f3.injective (Subtype.ext hab))
                · exfalso
                  exact ((hdisj (fn b)).2.2.2 (hfn_4 b hb0 hb1 hb2 hb3)).2.2.2 (hab ▸ hfn_3 a ha0 ha1 ha2 ha3)
                · exfalso
                  exact ((hdisj (fn a)).2.2.2 (hfn_4 a ha0 ha1 ha2 ha3)).2.2.2 (hab.symm ▸ hfn_3 b hb0 hb1 hb2 hb3)
                · simp only [fn, ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3, ↓reduceDIte] at hab
                  exact congrArg Subtype.val (f4.injective (Subtype.ext hab))
        let g : Fin 9 ↪ Fin N := ⟨fn, hinj⟩
        have hIsub : (I_set s d).image g ⊆ A := by
          intro y hy; rcases mem_image.1 hy with ⟨x, hxI, rfl⟩
          have hx0 : ¬ x.val < s := by have := (mem_filter.1 hxI).2.1; omega
          by_cases hxJ : x ∈ J_set s d t
          · exact (mem_inter.1 (hfn_1 x hx0 (mem_inter.2 ⟨hxI, hxJ⟩))).1
          · exact (mem_sdiff.1 (hfn_2 x hx0 (fun h => hxJ (mem_inter.1 h).2) (mem_sdiff.2 ⟨hxI, hxJ⟩))).1
        have hJsub : (J_set s d t).image g ⊆ B := by
          intro y hy; rcases mem_image.1 hy with ⟨x, hxJ, rfl⟩
          have hx0 : ¬ x.val < s := by
            have := (mem_filter.1 hxJ).2; rcases this with h | h <;> omega
          by_cases hxI : x ∈ I_set s d
          · exact (mem_inter.1 (hfn_1 x hx0 (mem_inter.2 ⟨hxI, hxJ⟩))).2
          · exact (mem_sdiff.1 (hfn_3 x hx0 (fun h => hxI (mem_inter.1 h).1)
              (fun h => hxI (mem_sdiff.1 h).1) (mem_sdiff.2 ⟨hxJ, hxI⟩))).1
        ⟨g, mem_filter.2 ⟨mem_univ _,
          fun i => by simp [g, fn, i.isLt],
          eq_of_subset_of_card_le hIsub (by rw [card_image_of_injective _ g.injective, hIc, hAc]),
          eq_of_subset_of_card_le hJsub (by rw [card_image_of_injective _ g.injective, hJc, hBc])⟩⟩
      left_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext; apply Function.Embedding.ext; intro x
        have hgr := (mem_filter.1 hg).2.1
        change (if h0 : x.val < s then r ⟨x.val, h0⟩
          else if h1 : x ∈ D1 then g x
          else if h2 : x ∈ D2 then g x
          else if h3 : x ∈ D3 then g x
          else g x) = g x
        by_cases h0 : x.val < s
        · simp only [h0, ↓reduceDIte]
          exact (hgr ⟨x.val, h0⟩).symm.trans (congrArg g (Fin.ext rfl))
        · simp only [h0, ↓reduceDIte]; split_ifs <;> rfl
      right_inv := fun ⟨f1, f2, f3, f4⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · apply Function.Embedding.ext; intro ⟨x, hx⟩; apply Subtype.ext
          have h0 : ¬ x.val < s := by have := (mem_filter.1 (mem_inter.1 hx).1).2.1; omega
          change (if h0' : x.val < s then r ⟨x.val, h0'⟩
            else if h1 : x ∈ D1 then (f1 ⟨x, h1⟩).1
            else if h2 : x ∈ D2 then (f2 ⟨x, h2⟩).1
            else if h3 : x ∈ D3 then (f3 ⟨x, h3⟩).1
            else (f4 _).1) = (f1 ⟨x, hx⟩).1
          simp only [h0, hx, ↓reduceDIte]
        · apply Function.Embedding.ext; intro ⟨x, hx⟩; apply Subtype.ext
          have h0 : ¬ x.val < s := by have := (mem_filter.1 (mem_sdiff.1 hx).1).2.1; omega
          have h1 : x ∉ D1 := fun h => (mem_sdiff.1 hx).2 (mem_inter.1 h).2
          change (if h0' : x.val < s then r ⟨x.val, h0'⟩
            else if h1' : x ∈ D1 then (f1 ⟨x, h1'⟩).1
            else if h2 : x ∈ D2 then (f2 ⟨x, h2⟩).1
            else if h3 : x ∈ D3 then (f3 ⟨x, h3⟩).1
            else (f4 _).1) = (f2 ⟨x, hx⟩).1
          simp only [h0, h1, hx, ↓reduceDIte]
        · apply Function.Embedding.ext; intro ⟨x, hx⟩; apply Subtype.ext
          have h0 : ¬ x.val < s := by
            have := (mem_filter.1 (mem_sdiff.1 hx).1).2; rcases this with h | h <;> omega
          have h1 : x ∉ D1 := fun h => (mem_sdiff.1 hx).2 (mem_inter.1 h).1
          have h2 : x ∉ D2 := fun h => (mem_sdiff.1 hx).2 (mem_sdiff.1 h).1
          change (if h0' : x.val < s then r ⟨x.val, h0'⟩
            else if h1' : x ∈ D1 then (f1 ⟨x, h1'⟩).1
            else if h2' : x ∈ D2 then (f2 ⟨x, h2'⟩).1
            else if h3 : x ∈ D3 then (f3 ⟨x, h3⟩).1
            else (f4 _).1) = (f3 ⟨x, hx⟩).1
          simp only [h0, h1, h2, hx, ↓reduceDIte]
        · apply Function.Embedding.ext; intro ⟨x, hx⟩; apply Subtype.ext
          have h0 : ¬ x.val < s := by have := (mem_filter.1 (mem_sdiff.1 hx).1).2; omega
          have h1 : x ∉ D1 := fun h => (mem_sdiff.1 hx).2 (mem_union_left _ (mem_inter.1 h).1)
          have h2 : x ∉ D2 := fun h => (mem_sdiff.1 hx).2 (mem_union_left _ (mem_sdiff.1 h).1)
          have h3 : x ∉ D3 := fun h => (mem_sdiff.1 hx).2 (mem_union_right _ (mem_sdiff.1 h).1)
          change (if h0' : x.val < s then r ⟨x.val, h0'⟩
            else if h1' : x ∈ D1 then (f1 ⟨x, h1'⟩).1
            else if h2' : x ∈ D2 then (f2 ⟨x, h2'⟩).1
            else if h3' : x ∈ D3 then (f3 ⟨x, h3'⟩).1
            else (f4 _).1) = (f4 ⟨x, hx⟩).1
          simp only [h0, h1, h2, h3, ↓reduceDIte] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_coe] at hcard
  have hFib_eq : (univ : Finset (Fin 9 ↪ Fin N)).filter (fun g : Fin 9 ↪ Fin N =>
        (∀ i : Fin s, g ⟨i.val, by omega⟩ = r i) ∧
        (I_set s d).image g = A ∧ (J_set s d t).image g = B) = Fib := by
    ext g; simp [Fib]
  rw [hFib_eq, hcard, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_embedding_eq, Fintype.card_embedding_eq,
    Fintype.card_embedding_eq, Fintype.card_embedding_eq,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    hD1c, hD2c, hD3c, hD4c, hC1c, hC2c, hC3c, hC4c,
    Nat.descFactorial_self, Nat.descFactorial_self]
  ring

private lemma sum_sos9_fiber {N s d t : ℕ} (hsd : s + 2 * d = 9) (h9N : 9 ≤ N) (htd : t ≤ d)
    (r : Fin s ↪ Fin N) (u : Finset (Fin N) → ℤ) :
    (∑ g ∈ (univ : Finset (Fin 9 ↪ Fin N)).filter (fun g : Fin 9 ↪ Fin N => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i),
        u ((I_set s d).image g) * u ((J_set s d t).image g)) =
      ((Nat.factorial t * Nat.factorial (d - t) * Nat.factorial (d - t) *
        Nat.descFactorial (N - 9 + t) t : ℕ) : ℤ) *
      ∑ p ∈ (((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
          (fun p => (p.1 ∩ p.2).card = t), u p.1 * u p.2 := by
  have hd5 : d < 5 := by omega
  have ht5 : t < 5 := by omega
  have hs_eq : s = 9 - 2 * d := by omega
  have hcards := set_cards_ok ⟨d, hd5⟩ ⟨t, ht5⟩ htd
  simp only [← hs_eq] at hcards
  obtain ⟨hIc, hJc, hD1c, _, _, _⟩ := hcards
  let Ext : Finset (Fin 9 ↪ Fin N) :=
    (univ : Finset (Fin 9 ↪ Fin N)).filter (fun g : Fin 9 ↪ Fin N => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i)
  let Pairs := (((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
    (fun p => (p.1 ∩ p.2).card = t)
  have hmaps : ∀ g ∈ Ext, ((I_set s d).image g, (J_set s d t).image g) ∈ Pairs := by
    intro g hg
    have hgr := (mem_filter.1 hg).2
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, mem_powersetCard.2 ⟨?_, ?_⟩⟩, ?_⟩
    · intro y hy; rcases mem_image.1 hy with ⟨x, hxI, rfl⟩
      refine mem_compl.2 fun hmr => ?_
      rcases mem_image.1 hmr with ⟨i, _, hi⟩
      rw [← hgr i] at hi
      have hval := congrArg Fin.val (g.injective hi)
      simp only at hval
      have hx := (mem_filter.1 hxI).2.1; have hi' := i.isLt; omega
    · rw [card_image_of_injective _ g.injective, hIc]
    · intro y hy; rcases mem_image.1 hy with ⟨x, hxJ, rfl⟩
      refine mem_compl.2 fun hmr => ?_
      rcases mem_image.1 hmr with ⟨i, _, hi⟩
      rw [← hgr i] at hi
      have hval := congrArg Fin.val (g.injective hi)
      simp only at hval
      have hx := (mem_filter.1 hxJ).2; have hi' := i.isLt; rcases hx with h | h <;> omega
    · rw [card_image_of_injective _ g.injective, hJc]
    · rw [← image_inter _ _ g.injective, card_image_of_injective _ g.injective, hD1c]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Fin 9 ↪ Fin N => ((I_set s d).image g, (J_set s d t).image g)) hmaps, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hconst : ∀ g ∈ Ext.filter (fun g : Fin 9 ↪ Fin N => ((I_set s d).image g, (J_set s d t).image g) = p),
      u ((I_set s d).image g) * u ((J_set s d t).image g) = u p.1 * u p.2 := by
    intro g hg
    have heq := (mem_filter.1 hg).2
    have h1 : (I_set s d).image g = p.1 := congrArg Prod.fst heq
    have h2 : (J_set s d t).image g = p.2 := congrArg Prod.snd heq
    rw [h1, h2]
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : Ext.filter (fun g : Fin 9 ↪ Fin N => ((I_set s d).image g, (J_set s d t).image g) = p) =
      (univ : Finset (Fin 9 ↪ Fin N)).filter (fun g : Fin 9 ↪ Fin N =>
        (∀ i : Fin s, g ⟨i.val, by omega⟩ = r i) ∧
        (I_set s d).image g = p.1 ∧ (J_set s d t).image g = p.2) := by
    ext g; simp [Ext, Prod.ext_iff]
  rw [show (Ext.filter (fun g : Fin 9 ↪ Fin N => ((I_set s d).image g, (J_set s d t).image g) = p)).card =
      ((univ : Finset (Fin 9 ↪ Fin N)).filter (fun g : Fin 9 ↪ Fin N =>
        (∀ i : Fin s, g ⟨i.val, by omega⟩ = r i) ∧
        (I_set s d).image g = p.1 ∧ (J_set s d t).image g = p.2)).card from congrArg Finset.card hfilt]
  rcases mem_filter.1 hp with ⟨hprod, hAB⟩
  rcases mem_product.1 hprod with ⟨hA, hB⟩
  exact_mod_cast fiber_card_4piece hsd h9N htd r p.1 p.2 hA hB hAB

private def matchesS {s : ℕ} (hs8 : s ≤ 9) (G : SimpleGraph (Fin 9)) (σ : SimpleGraph (Fin s)) : Prop :=
  ∀ i j : Fin s, G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ σ.Adj i j

private noncomputable def F_sos9 {s d : ℕ} (hsd : s + 2 * d = 9) (σ : SimpleGraph (Fin s))
    (u : SimpleGraph (Fin 9) → Finset (Fin 9) → ℤ) (G : SimpleGraph (Fin 9)) : ℤ :=
  if matchesS (by omega) G σ then
    ∑ t : Fin (d + 1), cCoeff d t.val * u G (I_set s d) * u G (J_set s d t.val)
  else 0

private lemma sum_sos9_nonneg {s d : ℕ} (hsd : s + 2 * d = 9) (H : SimpleGraph (Fin 25))
    (σ : SimpleGraph (Fin s))
    (u_graph : SimpleGraph (Fin 9) → Finset (Fin 9) → ℤ)
    (u_H : (Fin s ↪ Fin 25) → Finset (Fin 25) → ℤ)
    (hu : ∀ (g : Fin 9 ↪ Fin 25) (S : Finset (Fin 9)),
      S ⊆ R_set s →
      u_graph (H.comap g) S = u_H ((Fin.castLEEmb (by omega : s ≤ 9)).trans g) (S.image g)) :
    0 ≤ ∑ g : Fin 9 ↪ Fin 25, F_sos9 hsd σ u_graph (H.comap g) := by
  have hd5 : d < 5 := by omega
  have hmaps : ∀ g ∈ (univ : Finset (Fin 9 ↪ Fin 25)),
      (Fin.castLEEmb (by omega : s ≤ 9)).trans g ∈ (univ : Finset (Fin s ↪ Fin 25)) :=
    fun _ _ => mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_nonneg fun r _ => ?_
  have hfilt_eq : (univ : Finset (Fin 9 ↪ Fin 25)).filter
      (fun g => (Fin.castLEEmb (by omega : s ≤ 9)).trans g = r) =
      (univ : Finset (Fin 9 ↪ Fin 25)).filter (fun g => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i) := by
    ext g; simp only [mem_filter, mem_univ, true_and, Function.Embedding.ext_iff,
      Function.Embedding.trans_apply, Fin.castLEEmb_apply]; rfl
  rw [hfilt_eq]
  by_cases hR : ∀ i j : Fin s, H.Adj (r i) (r j) ↔ σ.Adj i j
  · have hterm : ∀ g ∈ (univ : Finset (Fin 9 ↪ Fin 25)).filter
        (fun g => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i),
        F_sos9 hsd σ u_graph (H.comap g) =
          ∑ t : Fin (d + 1), cCoeff d t.val *
            (u_H r ((I_set s d).image g) * u_H r ((J_set s d t.val).image g)) := by
      intro g hg
      have hgr := (mem_filter.1 hg).2
      have hm : matchesS (by omega) (H.comap g) σ := by
        intro i j; simp only [comap_adj, hgr]; exact hR i j
      have hrg : (Fin.castLEEmb (by omega : s ≤ 9)).trans g = r := by
        ext i; exact congrArg Fin.val (hgr i)
      unfold F_sos9
      simp only [hm, ↓reduceIte]
      refine sum_congr rfl fun t _ => ?_
      have hIsub : I_set s d ⊆ R_set s := fun x hx =>
        mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩
      have hJsub : J_set s d t.val ⊆ R_set s := fun x hx => by
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rcases (mem_filter.1 hx).2 with h | h <;> omega
      rw [hu g (I_set s d) hIsub, hu g (J_set s d t.val) hJsub, hrg]; ring
    rw [sum_congr rfl hterm, Finset.sum_comm]
    have hstep : ∀ t : Fin (d + 1),
        (∑ g ∈ (univ : Finset (Fin 9 ↪ Fin 25)).filter (fun g => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i),
          cCoeff d t.val * (u_H r ((I_set s d).image g) * u_H r ((J_set s d t.val).image g))) =
        ((Nat.factorial d * Nat.factorial d * Nat.descFactorial (16 + d) d : ℕ) : ℤ) *
        ∑ p ∈ (((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
          (fun p => (p.1 ∩ p.2).card = t.val), u_H r p.1 * u_H r p.2 := by
      intro t
      rw [← mul_sum, sum_sos9_fiber hsd (by decide : 9 ≤ 25) (by omega) r (u_H r), ← mul_assoc]
      congr 1
      exact coeff_cancel_25 ⟨d, hd5⟩ ⟨t.val, by omega⟩ (show t.val ≤ d by omega)
    simp_rw [hstep, ← mul_sum]
    have hpart : (∑ t : Fin (d + 1),
        ∑ p ∈ (((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
          (fun p => (p.1 ∩ p.2).card = t.val), u_H r p.1 * u_H r p.2) =
        ∑ p ∈ ((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d,
          u_H r p.1 * u_H r p.2 := by
      let P := ((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d
      let f_idx : Finset (Fin 25) × Finset (Fin 25) → Fin (d + 1) := fun p =>
        if h : (p.1 ∩ p.2).card < d + 1 then ⟨(p.1 ∩ p.2).card, h⟩ else ⟨0, by omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to (s := P) (g := f_idx) (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun t _ => ?_
      refine sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [mem_filter, P]
      refine and_congr_right fun hp => ?_
      have hle : (p.1 ∩ p.2).card ≤ d := by
        have h1 : (p.1 ∩ p.2).card ≤ p.1.card := card_le_card inter_subset_left
        have h2 : p.1.card = d := (mem_powersetCard.1 (mem_product.1 hp).1).2
        omega
      have hlt : (p.1 ∩ p.2).card < d + 1 := by omega
      simp only [f_idx, hlt, ↓reduceDIte, Fin.ext_iff]
    rw [hpart, Finset.sum_product]
    have hsq : (∑ x ∈ ((Finset.univ.image r)ᶜ).powersetCard d,
        ∑ y ∈ ((Finset.univ.image r)ᶜ).powersetCard d, u_H r x * u_H r y) =
        (∑ x ∈ ((Finset.univ.image r)ᶜ).powersetCard d, u_H r x) *
        (∑ y ∈ ((Finset.univ.image r)ᶜ).powersetCard d, u_H r y) := by
      rw [Finset.sum_mul]; refine sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [hsq]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  · refine le_of_eq (Eq.symm (sum_eq_zero fun g hg => ?_))
    have hgr := (mem_filter.1 hg).2
    have hnot : ¬ matchesS (by omega) (H.comap g) σ := by
      intro hm; apply hR; intro i j; simpa only [comap_adj, hgr] using hm i j
    simp [F_sos9, hnot]

private noncomputable def permEquivEmb9 : Equiv.Perm (Fin 9) ≃ (Fin 9 ↪ Fin 9) where
  toFun σ := σ.toEmbedding
  invFun g := Equiv.ofBijective g (Finite.injective_iff_bijective.1 g.injective)
  left_inv σ := by ext i; rfl
  right_inv g := by ext i; rfl

private lemma symm_sos9_eq {s d : ℕ} (hsd : s + 2 * d = 9) (G : SimpleGraph (Fin 9))
    (σ : SimpleGraph (Fin s))
    (u_graph : SimpleGraph (Fin 9) → Finset (Fin 9) → ℤ)
    (u_G : (Fin s ↪ Fin 9) → Finset (Fin 9) → ℤ)
    (hu : ∀ (g : Fin 9 ↪ Fin 9) (S : Finset (Fin 9)),
      S ⊆ R_set s →
      u_graph (G.comap g) S = u_G ((Fin.castLEEmb (by omega : s ≤ 9)).trans g) (S.image g)) :
    (∑ π : Equiv.Perm (Fin 9), F_sos9 hsd σ u_graph (G.comap π)) =
      ∑ r ∈ (univ : Finset (Fin s ↪ Fin 9)).filter
          (fun r => ∀ i j : Fin s, G.Adj (r i) (r j) ↔ σ.Adj i j),
        ∑ p ∈ ((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d,
          wCoeff d (p.1 ∩ p.2).card * (u_G r p.1 * u_G r p.2) := by
  have hd5 : d < 5 := by omega
  have hperm : (∑ π : Equiv.Perm (Fin 9), F_sos9 hsd σ u_graph (G.comap π)) =
      ∑ g : Fin 9 ↪ Fin 9, F_sos9 hsd σ u_graph (G.comap g) :=
    Fintype.sum_equiv permEquivEmb9 _ _ (fun _ => rfl)
  rw [hperm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Fin 9 ↪ Fin 9 =>
      (Fin.castLEEmb (by omega : s ≤ 9)).trans g) (t := univ) (fun _ _ => mem_univ _)]
  rw [Finset.sum_filter]
  refine sum_congr rfl fun r _ => ?_
  have hfilt_eq : (univ : Finset (Fin 9 ↪ Fin 9)).filter
      (fun g => (Fin.castLEEmb (by omega : s ≤ 9)).trans g = r) =
      (univ : Finset (Fin 9 ↪ Fin 9)).filter (fun g => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i) := by
    ext g; simp only [mem_filter, mem_univ, true_and, Function.Embedding.ext_iff,
      Function.Embedding.trans_apply, Fin.castLEEmb_apply]; rfl
  rw [hfilt_eq]
  by_cases hR : ∀ i j : Fin s, G.Adj (r i) (r j) ↔ σ.Adj i j
  · rw [if_pos hR]
    have hterm : ∀ g ∈ (univ : Finset (Fin 9 ↪ Fin 9)).filter
        (fun g => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i),
        F_sos9 hsd σ u_graph (G.comap g) =
          ∑ t : Fin (d + 1), cCoeff d t.val *
            (u_G r ((I_set s d).image g) * u_G r ((J_set s d t.val).image g)) := by
      intro g hg
      have hgr := (mem_filter.1 hg).2
      have hm : matchesS (by omega) (G.comap g) σ := by
        intro i j; simp only [comap_adj, hgr]; exact hR i j
      have hrg : (Fin.castLEEmb (by omega : s ≤ 9)).trans g = r := by
        ext i; exact congrArg Fin.val (hgr i)
      unfold F_sos9
      simp only [hm, ↓reduceIte]
      refine sum_congr rfl fun t _ => ?_
      have hIsub : I_set s d ⊆ R_set s := fun x hx =>
        mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩
      have hJsub : J_set s d t.val ⊆ R_set s := fun x hx => by
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rcases (mem_filter.1 hx).2 with h | h <;> omega
      rw [hu g (I_set s d) hIsub, hu g (J_set s d t.val) hJsub, hrg]; ring
    rw [sum_congr rfl hterm, Finset.sum_comm]
    have hstep : ∀ t : Fin (d + 1),
        (∑ g ∈ (univ : Finset (Fin 9 ↪ Fin 9)).filter (fun g => ∀ i : Fin s, g ⟨i.val, by omega⟩ = r i),
          cCoeff d t.val * (u_G r ((I_set s d).image g) * u_G r ((J_set s d t.val).image g))) =
        ∑ p ∈ (((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
          (fun p => (p.1 ∩ p.2).card = t.val), wCoeff d (p.1 ∩ p.2).card * (u_G r p.1 * u_G r p.2) := by
      intro t
      rw [← mul_sum, sum_sos9_fiber hsd (le_refl 9) (by omega) r (u_G r), ← mul_assoc]
      have h8 : 9 - 9 + t.val = t.val := by omega
      rw [h8, coeff_cancel_8 ⟨d, hd5⟩ ⟨t.val, by omega⟩ (show t.val ≤ d by omega), mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.1 hp).2]
    simp_rw [hstep]
    let P := ((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d
    let f_idx : Finset (Fin 9) × Finset (Fin 9) → Fin (d + 1) := fun p =>
      if h : (p.1 ∩ p.2).card < d + 1 then ⟨(p.1 ∩ p.2).card, h⟩ else ⟨0, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to (s := P) (g := f_idx) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun t _ => ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [mem_filter, P]
    refine and_congr_right fun hp => ?_
    have hle : (p.1 ∩ p.2).card ≤ d := by
      have h1 : (p.1 ∩ p.2).card ≤ p.1.card := card_le_card inter_subset_left
      have h2 : p.1.card = d := (mem_powersetCard.1 (mem_product.1 hp).1).2
      omega
    have hlt : (p.1 ∩ p.2).card < d + 1 := by omega
    simp only [f_idx, hlt, ↓reduceDIte, Fin.ext_iff]
  · simp only [hR, ↓reduceIte]
    refine sum_eq_zero fun g hg => ?_
    have hgr := (mem_filter.1 hg).2
    have hnot : ¬ matchesS (by omega) (G.comap g) σ := by
      intro hm; apply hR; intro i j; simpa only [comap_adj, hgr] using hm i j
    simp [F_sos9, hnot]



/- 1. Isomorphism invariance of the 2-step degree fingerprint `fpGraph` -/

private noncomputable def vCode {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  32 * (∑ u : Fin n, if G.Adj v u then 1 else 0) +
    ∑ u : Fin n, if G.Adj v u then (∑ w : Fin n, if G.Adj u w then 1 else 0) else 0

private lemma vCode_comap {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) (v : Fin n) :
    vCode (G.comap π) v = vCode G (π v) := by
  unfold vCode
  simp only [comap_adj]
  have hdeg : ∀ a : Fin n,
      (∑ u : Fin n, if G.Adj (π a) (π u) then (1 : ℕ) else 0) =
      ∑ u : Fin n, if G.Adj (π a) u then (1 : ℕ) else 0 := fun a =>
    Fintype.sum_equiv π _ _ (fun _ => rfl)
  rw [hdeg v]
  congr 1
  refine Fintype.sum_equiv π _ _ fun u => ?_
  rw [hdeg u]

private def packList256 : List ℕ → ℕ
  | [] => 0
  | x :: xs => packList256 xs * 256 + x

private noncomputable def fpGraph {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  packList256 (((Finset.univ : Finset (Fin n)).val.map (vCode G)).sort (· ≤ ·)).reverse

private lemma fpGraph_comap {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    fpGraph (G.comap π) = fpGraph G := by
  unfold fpGraph
  congr 2
  have hmap : (Finset.univ : Finset (Fin n)).val.map (vCode (G.comap π)) =
      (Finset.univ : Finset (Fin n)).val.map (vCode G) := by
    have hcomp : vCode (G.comap π) = vCode G ∘ π := funext (vCode_comap G π)
    rw [hcomp, ← Multiset.map_map]
    congr 1
    have hbij : (Finset.univ : Finset (Fin n)).map π.toEmbedding = Finset.univ := by
      ext x; simp only [mem_map, mem_univ, true_and, iff_true, Equiv.coe_toEmbedding]
      exact ⟨π.symm x, by simp⟩
    exact (Finset.map_val _ _).symm.trans (congrArg Finset.val hbij)
  rw [hmap]

private lemma fpGraph_ne_no_emb {s : ℕ} (G : SimpleGraph (Fin 9)) (σ : SimpleGraph (Fin s))
    (S : Finset (Fin 9)) (enumS : Fin s ↪ Fin 9) (himg : Finset.univ.image enumS = S)
    (hfp : fpGraph (G.comap enumS) ≠ fpGraph σ) :
    ¬ ∃ r : Fin s ↪ Fin 9, Finset.univ.image r = S ∧
      ∀ i j : Fin s, G.Adj (r i) (r j) ↔ σ.Adj i j := by
  rintro ⟨r, hrS, hrAdj⟩
  have hmem : ∀ i : Fin s, ∃ j : Fin s, enumS j = r i := by
    intro i
    have hi : r i ∈ Finset.univ.image enumS := himg.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ i)
    rcases mem_image.1 hi with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let f : Fin s → Fin s := fun i => (hmem i).choose
  have hf_spec : ∀ i : Fin s, enumS (f i) = r i := fun i => (hmem i).choose_spec
  have hfinj : Function.Injective f := by
    intro a b hab
    exact r.injective ((hf_spec a).symm.trans ((congrArg enumS hab).trans (hf_spec b)))
  let π : Equiv.Perm (Fin s) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  have hGeq : (G.comap enumS).comap π = σ := by
    ext i j
    simp only [comap_adj, π, Equiv.ofBijective_apply, hf_spec]
    exact hrAdj i j
  apply hfp
  rw [← hGeq, fpGraph_comap]

/- 2. Partitioning embeddings by unordered s-subsets and Aut(σ) -/

private def isAut {s : ℕ} (σ : SimpleGraph (Fin s)) (τ : Equiv.Perm (Fin s)) : Prop :=
  ∀ i j : Fin s, σ.Adj (τ i) (τ j) ↔ σ.Adj i j

private lemma sum_emb_by_subset_aut {s : ℕ} (G : SimpleGraph (Fin 9)) (σ : SimpleGraph (Fin s))
    (f : (Fin s ↪ Fin 9) → ℤ)
    (embOfSub : Finset (Fin 9) → Option (Fin s ↪ Fin 9))
    (h_some : ∀ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard s, ∀ r0 : Fin s ↪ Fin 9,
      embOfSub S = some r0 →
        Finset.univ.image r0 = S ∧ ∀ i j : Fin s, G.Adj (r0 i) (r0 j) ↔ σ.Adj i j)
    (h_none : ∀ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard s,
      embOfSub S = none →
        ¬ ∃ r : Fin s ↪ Fin 9, Finset.univ.image r = S ∧
          ∀ i j : Fin s, G.Adj (r i) (r j) ↔ σ.Adj i j) :
    (∑ r ∈ (Finset.univ : Finset (Fin s ↪ Fin 9)).filter
        (fun r : Fin s ↪ Fin 9 => ∀ i j : Fin s, G.Adj (r i) (r j) ↔ σ.Adj i j), f r) =
      ∑ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard s,
        match embOfSub S with
        | none => 0
        | some r0 =>
          ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin s))).filter (isAut σ),
            f (τ.toEmbedding.trans r0) := by
  let Embs := (Finset.univ : Finset (Fin s ↪ Fin 9)).filter
    (fun r : Fin s ↪ Fin 9 => ∀ i j : Fin s, G.Adj (r i) (r j) ↔ σ.Adj i j)
  have hmaps : ∀ r ∈ Embs, Finset.univ.image r ∈ (Finset.univ : Finset (Fin 9)).powersetCard s := by
    intro r _
    exact mem_powersetCard.2 ⟨subset_univ _, by rw [card_image_of_injective _ r.injective, card_univ, Fintype.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin s ↪ Fin 9 => Finset.univ.image r) hmaps]
  refine sum_congr rfl fun S hS => ?_
  cases hopt : embOfSub S with
  | none =>
    refine sum_eq_zero fun r hr => ?_
    rcases mem_filter.1 hr with ⟨hrE, hrS⟩
    exact absurd ⟨r, hrS, (mem_filter.1 hrE).2⟩ (h_none S hS hopt)
  | some r0 =>
    obtain ⟨hr0S, hr0Adj⟩ := h_some S hS r0 hopt
    refine Finset.sum_nbij'
      (fun r =>
        if h : Finset.univ.image r = S then
          Equiv.ofBijective (fun i =>
            (mem_image.1 (hr0S.symm ▸ h ▸ mem_image_of_mem r (mem_univ i))).choose)
            (Finite.injective_iff_bijective.1 fun a b hab => by
              have ha := (mem_image.1 (hr0S.symm ▸ h ▸ mem_image_of_mem r (mem_univ a))).choose_spec.2
              have hb := (mem_image.1 (hr0S.symm ▸ h ▸ mem_image_of_mem r (mem_univ b))).choose_spec.2
              exact r.injective (ha.symm.trans ((congrArg r0 hab).trans hb)))
        else Equiv.refl _)
      (fun τ => τ.toEmbedding.trans r0)
      ?_ ?_ ?_ ?_ ?_
    · intro r hr
      rcases mem_filter.1 hr with ⟨hrE, hrS⟩
      have hrAdj := (mem_filter.1 hrE).2
      refine mem_filter.2 ⟨mem_univ _, fun i j => ?_⟩
      simp only [hrS, ↓reduceDIte, Equiv.ofBijective_apply]
      have hi := (mem_image.1 (hr0S.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ i))).choose_spec.2
      have hj := (mem_image.1 (hr0S.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ j))).choose_spec.2
      rw [← hr0Adj, hi, hj, hrAdj]
    · intro τ hτ
      have hτA := (mem_filter.1 hτ).2
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun i j => ?_⟩, ?_⟩
      · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
        rw [hr0Adj, hτA]
      · rw [← hr0S]
        ext x; simp only [mem_image, mem_univ, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
    · intro r hr
      rcases mem_filter.1 hr with ⟨_, hrS⟩
      apply Function.Embedding.ext; intro i
      simp only [hrS, ↓reduceDIte, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.ofBijective_apply]
      exact (mem_image.1 (hr0S.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ i))).choose_spec.2
    · intro τ hτ
      have himg : Finset.univ.image (τ.toEmbedding.trans r0) = S := by
        rw [← hr0S]
        ext x; simp only [mem_image, mem_univ, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
      ext i
      simp only [himg, ↓reduceDIte, Equiv.ofBijective_apply]
      have hi := (mem_image.1 (hr0S.symm ▸ himg ▸ mem_image_of_mem (τ.toEmbedding.trans r0) (mem_univ i))).choose_spec.2
      exact congrArg Fin.val (r0.injective hi)
    · intro r hr
      rcases mem_filter.1 hr with ⟨_, hrS⟩
      congr 1
      apply Function.Embedding.ext; intro i
      simp only [hrS, ↓reduceDIte, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.ofBijective_apply]
      exact ((mem_image.1 (hr0S.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ i))).choose_spec.2).symm

/- 3. Exact `q_orbit_eq` lemma for `Aut(σ)`-orbit-compressed `Q` tables -/

private lemma isAut_mul {s : ℕ} {σ : SimpleGraph (Fin s)} {τ ρ : Equiv.Perm (Fin s)}
    (hτ : isAut σ τ) (hρ : isAut σ ρ) : isAut σ (τ * ρ) := by
  intro i j; simp only [Equiv.Perm.mul_apply]; rw [hτ, hρ]

private lemma isAut_inv {s : ℕ} {σ : SimpleGraph (Fin s)} {τ : Equiv.Perm (Fin s)}
    (hτ : isAut σ τ) : isAut σ τ⁻¹ := by
  intro i j
  have := hτ (τ⁻¹ i) (τ⁻¹ j)
  simpa using this.symm


private lemma natPow_eq (a b : Nat) : Nat.pow a b = a ^ b := by
  induction b with
  | zero => rfl
  | succ k ih => change Nat.pow a k * a = a ^ k * a; rw [ih]

private def adj8 (g i j : Nat) : Bool := (g / Nat.pow 2 (9 * i + j)) % 2 == 1

private def graphOfNat (n : Nat) (g : Nat) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (adj8 g i.val j.val = true ∨ adj8 g j.val i.val = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def isSymLoopless (n g : Nat) : Bool :=
  evalNat g fun g =>
  (List.range n).all fun i => !adj8 g i i &&
    (List.range n).all fun j => adj8 g i j == adj8 g j i

private lemma graphOfNat_adj_iff {n g : Nat} (hsym : isSymLoopless n g = true)
    (i j : Fin n) : (graphOfNat n g).Adj i j ↔ adj8 g i.val j.val = true := by
  unfold isSymLoopless at hsym
  simp only [evalNat_eq, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hsym
  have hii := (hsym i.val i.isLt).1
  have hij := (hsym i.val i.isLt).2 j.val j.isLt
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rw [hij]; exact h
  · intro h
    refine ⟨fun heq => ?_, Or.inl h⟩
    subst heq; rw [hii] at h; exact Bool.false_ne_true h

private lemma sum_pow2_bit {k : ℕ} (f : Fin k → Bool) (u : Fin k) :
    ((∑ i : Fin k, if f i then 2 ^ i.val else 0) / 2 ^ u.val) % 2 = if f u then 1 else 0 := by
  have hsplit : (∑ i : Fin k, if f i then 2 ^ i.val else 0) =
      (∑ i ∈ univ.filter (fun i : Fin k => i.val < u.val), if f i then 2 ^ i.val else 0) +
      (if f u then 2 ^ u.val else 0) +
      (∑ i ∈ univ.filter (fun i : Fin k => u.val < i.val), if f i then 2 ^ i.val else 0) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun i : Fin k => i.val < u.val)
      (fun i => if f i then 2 ^ i.val else 0)).symm
    rw [h1]
    have h2 : univ.filter (fun i : Fin k => ¬ i.val < u.val) =
        insert u (univ.filter (fun i : Fin k => u.val < i.val)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [h2, sum_insert (by simp), ← add_assoc]
  have hlo : (∑ i ∈ univ.filter (fun i : Fin k => i.val < u.val), if f i then 2 ^ i.val else 0) < 2 ^ u.val := by
    calc _ ≤ ∑ i ∈ univ.filter (fun i : Fin k => i.val < u.val), 2 ^ i.val := by
            refine sum_le_sum fun i _ => ?_; split_ifs <;> simp
      _ = ∑ m ∈ Finset.range u.val, 2 ^ m := by
            refine Finset.sum_nbij' (fun i => i.val) (fun m => if h : m < k then ⟨m, h⟩ else u) ?_ ?_ ?_ ?_ ?_
            · intro i hi; exact mem_range.2 (mem_filter.1 hi).2
            · intro m hm; have hu := u.isLt; have hmk : m < k := by have := mem_range.1 hm; omega
              simp [hmk]; exact mem_range.1 hm
            · intro i _; simp [i.isLt]
            · intro m hm; have hu := u.isLt; have hmk : m < k := by have := mem_range.1 hm; omega
              simp [hmk]
            · intro _ _; rfl
      _ < 2 ^ u.val := by
            have h1 := Nat.geomSum_eq (by decide : 2 ≤ 2) u.val; simp at h1
            have h2 : 1 ≤ 2 ^ u.val := Nat.one_le_two_pow; omega
  have hhi : ∃ q, (∑ i ∈ univ.filter (fun i : Fin k => u.val < i.val), if f i then 2 ^ i.val else 0) =
      2 * 2 ^ u.val * q := by
    have hdvd : ∀ i ∈ univ.filter (fun i : Fin k => u.val < i.val),
        2 * 2 ^ u.val ∣ (if f i then 2 ^ i.val else 0) := by
      intro i hi; split_ifs
      · have hlt : u.val + 1 ≤ i.val := (mem_filter.1 hi).2
        refine ⟨2 ^ (i.val - (u.val + 1)), ?_⟩
        rw [mul_comm 2, ← pow_succ, ← pow_add, Nat.add_sub_of_le hlt]
      · exact dvd_zero _
    exact Finset.dvd_sum hdvd
  rcases hhi with ⟨q, hq⟩
  rw [hsplit, hq]
  set lo := ∑ i ∈ univ.filter (fun i : Fin k => i.val < u.val), if f i then 2 ^ i.val else 0
  have hpos : 0 < 2 ^ u.val := by positivity
  cases hfu : f u
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have heq : lo + 2 * 2 ^ u.val * q = lo + 2 ^ u.val * (2 * q) := by ring
    rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]; omega
  · simp only [↓reduceIte]
    have heq : lo + 2 ^ u.val + 2 * 2 ^ u.val * q = lo + 2 ^ u.val * (2 * q + 1) := by ring
    rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]; omega


private lemma bad25_even (H : SimpleGraph (Fin 25)) (c : Fin 25 → Bool) :
    2 ∣ bad25 H c := by
  let K : SimpleGraph (Fin 25) :=
    { Adj := fun u v => H.Adj u v ∧ c u = c v
      symm := ⟨fun _ _ h => ⟨(H.adj_comm _ _).1 h.1, h.2.symm⟩⟩
      loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩ }
  have hsum : bad25 H c = 2 * K.edgeFinset.card := by
    rw [← K.sum_degrees_eq_twice_card_edges]
    unfold bad25
    refine sum_congr rfl fun u _ => ?_
    rw [← K.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
    congr 1; ext v; simp [K, SimpleGraph.mem_neighborFinset]
  rw [hsum]; exact dvd_mul_right _ _


private lemma symm_cut7_eq (B : ℕ) (G : SimpleGraph (Fin 9)) (R : SimpleGraph (Fin 7))
    (P : Fin 7 → ℤ) (P_out : (Fin 7 → Bool) → ℤ) :
    (∑ π : Equiv.Perm (Fin 9), F_cut7 B R P P_out (G.comap π)) =
      ∑ r ∈ (univ : Finset (Fin 7 ↪ Fin 9)).filter
          (fun r => ∀ i j : Fin 7, G.Adj (r i) (r j) ↔ R.Adj i j),
        ∑ x ∈ (univ.image r)ᶜ, ∑ y ∈ ((univ.image r)ᶜ).erase x,
          ((if G.Adj x y then 306 * wPair (P_out (fun i => decide (G.Adj x (r i))))
              (P_out (fun i => decide (G.Adj y (r i)))) else 0) +
           (∑ i : Fin 7, if G.Adj (r i) x then
              36 * wPair (P i) (P_out (fun j => decide (G.Adj x (r j)))) else 0) +
           (∑ i : Fin 7, ∑ j : Fin 7, if R.Adj i j then wPair (P i) (P j) else 0) - 64 * (B : ℤ)) := by
  have hperm : (∑ π : Equiv.Perm (Fin 9), F_cut7 B R P P_out (G.comap π)) =
      ∑ g : Fin 9 ↪ Fin 9, F_cut7 B R P P_out (G.comap g) :=
    Fintype.sum_equiv permEquivEmb9 _ _ (fun _ => rfl)
  rw [hperm]
  have hsp := Fintype.sum_equiv (emb9Split7 (N := 9))
    (fun g : Fin 9 ↪ Fin 9 => F_cut7 B R P P_out (G.comap g))
    (fun q => F_cut7 B R P P_out (G.comap (emb9Split7.symm q)))
    (fun g => by simp)
  rw [hsp, Fintype.sum_sigma, Finset.sum_filter]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_sigma]
  by_cases hR : ∀ i j : Fin 7, G.Adj (r i) (r j) ↔ R.Adj i j
  · rw [if_pos hR]
    rw [← Finset.sum_coe_sort (s := (univ.image r)ᶜ)]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => by simp) _ _ fun x => ?_
    simp only [Equiv.subtypeEquivRight_apply_coe]
    rw [← Finset.sum_coe_sort (s := ((univ.image r)ᶜ).erase x.1)]
    refine sum_congr rfl fun y _ => ?_
    have hmR : matchesR (G.comap (emb9Split7.symm ⟨r, x, y⟩)) R := by
      intro i j
      simp only [comap_adj, emb9Split7, Equiv.coe_fn_symm_mk, Function.Embedding.coeFn_mk,
        i.isLt, j.isLt, ↓reduceDIte]
      exact hR i j
    unfold F_cut7
    rw [if_pos hmR]
    unfold mask7
    have h6 : (7 : Fin 9).val < 7 ↔ False := by decide
    have h66 : (7 : Fin 9).val = 7 ↔ True := by decide
    have h7 : (8 : Fin 9).val < 7 ↔ False := by decide
    have h76 : (8 : Fin 9).val = 7 ↔ False := by decide
    simp only [comap_adj, emb9Split7, Equiv.coe_fn_symm_mk, Function.Embedding.coeFn_mk,
      Fin.isLt, ↓reduceDIte, Fin.eta, h6, h66, h7, h76, ↓reduceIte]
  · rw [if_neg hR]
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    have hnot : ¬ matchesR (G.comap (emb9Split7.symm ⟨r, x, y⟩)) R := by
      intro hm; apply hR; intro i j
      simpa only [comap_adj, emb9Split7, Equiv.coe_fn_symm_mk, Function.Embedding.coeFn_mk,
        i.isLt, j.isLt, ↓reduceDIte] using hm i j
    simp [F_cut7, hnot]


private lemma symm_r7_eb_eq (G : SimpleGraph (Fin 9)) (R : SimpleGraph (Fin 7)) (a b : ℤ) :
    (∑ π : Equiv.Perm (Fin 9), F_r7_eb R a b (G.comap π)) =
      ∑ r ∈ (univ : Finset (Fin 7 ↪ Fin 9)).filter
          (fun r => ∀ i j : Fin 7, G.Adj (r i) (r j) ↔ R.Adj i j),
        ∑ x ∈ (univ.image r)ᶜ, ∑ y ∈ ((univ.image r)ᶜ).erase x,
          (a * ((if G.Adj x y then (306 : ℤ) else 0) +
                (∑ i : Fin 7, if G.Adj (r i) x then (36 : ℤ) else 0) +
                (∑ i : Fin 7, ∑ j : Fin 7, if R.Adj i j then (1 : ℤ) else 0)) + b) := by
  have hperm : (∑ π : Equiv.Perm (Fin 9), F_r7_eb R a b (G.comap π)) =
      ∑ g : Fin 9 ↪ Fin 9, F_r7_eb R a b (G.comap g) :=
    Fintype.sum_equiv permEquivEmb9 _ _ (fun _ => rfl)
  rw [hperm]
  have hsp := Fintype.sum_equiv (emb9Split7 (N := 9))
    (fun g : Fin 9 ↪ Fin 9 => F_r7_eb R a b (G.comap g))
    (fun q => F_r7_eb R a b (G.comap (emb9Split7.symm q)))
    (fun g => by simp)
  rw [hsp, Fintype.sum_sigma, Finset.sum_filter]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_sigma]
  by_cases hR : ∀ i j : Fin 7, G.Adj (r i) (r j) ↔ R.Adj i j
  · rw [if_pos hR]
    rw [← Finset.sum_coe_sort (s := (univ.image r)ᶜ)]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => by simp) _ _ fun x => ?_
    simp only [Equiv.subtypeEquivRight_apply_coe]
    rw [← Finset.sum_coe_sort (s := ((univ.image r)ᶜ).erase x.1)]
    refine sum_congr rfl fun y _ => ?_
    have hmR : matchesR (G.comap (emb9Split7.symm ⟨r, x, y⟩)) R := by
      intro i j
      simp only [comap_adj, emb9Split7, Equiv.coe_fn_symm_mk, Function.Embedding.coeFn_mk,
        i.isLt, j.isLt, ↓reduceDIte]
      exact hR i j
    unfold F_r7_eb
    rw [if_pos hmR]
    have h6 : (7 : Fin 9).val < 7 ↔ False := by decide
    have h66 : (7 : Fin 9).val = 7 ↔ True := by decide
    have h7 : (8 : Fin 9).val < 7 ↔ False := by decide
    have h76 : (8 : Fin 9).val = 7 ↔ False := by decide
    simp only [comap_adj, emb9Split7, Equiv.coe_fn_symm_mk, Function.Embedding.coeFn_mk,
      Fin.isLt, ↓reduceDIte, Fin.eta, h6, h66, h7, h76, ↓reduceIte]
  · rw [if_neg hR]
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    have hnot : ¬ matchesR (G.comap (emb9Split7.symm ⟨r, x, y⟩)) R := by
      intro hm; apply hR; intro i j
      simpa only [comap_adj, emb9Split7, Equiv.coe_fn_symm_mk, Function.Embedding.coeFn_mk,
        i.isLt, j.isLt, ↓reduceDIte] using hm i j
    simp [F_r7_eb, hnot]

private lemma sum_pair_offdiag {α : Type*} [DecidableEq α] {u v : α} (huv : u ≠ v) (f : α → α → ℤ) :
    (∑ x ∈ ({u, v} : Finset α), ∑ y ∈ ({u, v} : Finset α).erase x, f x y) = f u v + f v u := by
  rw [Finset.sum_pair huv]
  have h1 : ({u, v} : Finset α).erase u = {v} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; constructor
    · rintro ⟨hxu, rfl | rfl⟩; exact absurd rfl hxu; rfl
    · rintro rfl; exact ⟨huv.symm, Or.inr rfl⟩
  have h2 : ({u, v} : Finset α).erase v = {u} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; constructor
    · rintro ⟨hxv, rfl | rfl⟩; rfl; exact absurd rfl hxv
    · rintro rfl; exact ⟨huv, Or.inl rfl⟩
  rw [h1, h2, sum_singleton, sum_singleton]


private def decPerm (code i : Nat) : Nat := (code / Nat.pow 2 (3 * i)) % 8

private def packListPerm : List Nat → Nat
  | [] => 0
  | x :: xs => x + 8 * packListPerm xs

private lemma decPerm_packListPerm (l : List Nat) (hlt : ∀ x ∈ l, x < 8) :
    ∀ i < l.length, decPerm (packListPerm l) i = l[i]! := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero =>
      have hx : x < 8 := hlt x (List.mem_cons_self ..)
      unfold decPerm packListPerm
      simp only [natPow_eq, mul_zero, pow_zero, Nat.div_one, List.getElem!_cons_zero]
      omega
    | succ i' =>
      have hx : x < 8 := hlt x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, y < 8 := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
      have hi' : i' < xs.length := by simpa using hi
      have hdiv : (x + 8 * packListPerm xs) / (2 ^ (3 * (i' + 1))) =
          packListPerm xs / (2 ^ (3 * i')) := by
        have hpow : 2 ^ (3 * (i' + 1)) = 8 * 2 ^ (3 * i') := by ring
        rw [hpow, ← Nat.div_div_eq_div_mul]
        congr 1
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hx, zero_add]
      unfold decPerm packListPerm
      simp only [natPow_eq]
      rw [hdiv]
      simpa [decPerm] using ih hxs i' hi'

private lemma packListPerm_decPerm_eq (s code : Nat) (hbd : code < 2 ^ (3 * s)) :
    packListPerm ((List.range s).map (decPerm code)) = code := by
  induction s generalizing code with
  | zero => simp at hbd; simp [packListPerm, hbd]
  | succ s' ih =>
    have hpow : 2 ^ (3 * (s' + 1)) = 8 * 2 ^ (3 * s') := by ring
    have hq : code / 8 < 2 ^ (3 * s') := by omega
    have hmap : (List.range (s' + 1)).map (decPerm code) =
        (code % 8) :: (List.range s').map (decPerm (code / 8)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · unfold decPerm; simp
      · refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply, decPerm, natPow_eq]
        have hp : 2 ^ (3 * (i + 1)) = 8 * 2 ^ (3 * i) := by ring
        rw [hp, ← Nat.div_div_eq_div_mul]
    rw [hmap, packListPerm, ih (code / 8) hq]
    omega

private def isPermPack (s code : Nat) : Bool :=
  (code < 2 ^ (3 * s)) &&
  (List.range s).all fun i =>
    evalNat (decPerm code i) fun pi => (pi < s) &&
      (List.range i).all fun j => pi != decPerm code j

private def isAutPack (s g code : Nat) : Bool :=
  (List.range s).all fun i =>
    evalNat (decPerm code i) fun pi =>
      (List.range i).all fun j => adj8 g pi (decPerm code j) == adj8 g i j

private lemma elem_eq_true_iff (x : Nat) (l : List Nat) : l.elem x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [List.elem]
  | cons a as ih =>
    simp only [List.elem, List.mem_cons]
    by_cases h : x = a
    · subst h; simp
    · have hne : (x == a) = false := beq_false_of_ne h
      simp [hne, h]

private def listNodup : List Nat → Bool
  | [] => true
  | x :: xs => !xs.elem x && listNodup xs

private lemma listNodup_sound : ∀ L : List Nat, listNodup L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    unfold listNodup at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := fun hm => by rw [(elem_eq_true_iff x xs).2 hm] at h; exact Bool.false_ne_true h.1.symm
    exact List.nodup_cons.2 ⟨hnot, listNodup_sound xs h.2⟩

private def removeFirst (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x == y then ys else y :: removeFirst x ys

private lemma mem_removeFirst_of_ne {x z : Nat} (hne : z ≠ x) :
    ∀ {L : List Nat}, z ∈ L → z ∈ removeFirst x L
  | [], h => nomatch h
  | y :: ys, h => by
    unfold removeFirst
    rcases List.mem_cons.1 h with rfl | hz
    · have : (x == z) = false := beq_false_of_ne hne.symm
      rw [this]; simp
    · split_ifs
      · exact hz
      · exact List.mem_cons_of_mem y (mem_removeFirst_of_ne hne hz)

private def compatRev (g k v : Nat) : List Nat → Bool
  | [] => true
  | u :: us => (adj8 g k us.length == adj8 g v u) && compatRev g k v us

private lemma compatRev_eq_true {g k v : Nat} (f : Nat → Nat) :
    ∀ m, (∀ i < m, adj8 g k i = adj8 g v (f i)) →
      compatRev g k v ((List.range m).map f).reverse = true
  | 0, _ => rfl
  | m + 1, h => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
    unfold compatRev
    simp only [List.length_reverse, List.length_map, List.length_range, Bool.and_eq_true, beq_iff_eq]
    exact ⟨h m (Nat.lt_succ_self m), compatRev_eq_true f m fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

private def checkAutBT (g : Nat) (L : List Nat) : Nat → List Nat → List Nat → Bool
  | 0, acc, _ => L.elem (packListPerm acc.reverse)
  | fuel + 1, acc, rem =>
    rem.all fun v => !compatRev g acc.length v acc ||
      checkAutBT g L fuel (v :: acc) (removeFirst v rem)

private lemma checkAutBT_sound {s g : Nat} (hsym : isSymLoopless s g = true) (L : List Nat)
    (τ : Equiv.Perm (Fin s)) (hτ : isAut (graphOfNat s g) τ) :
    let f : Nat → Nat := fun i => if h : i < s then (τ ⟨i, h⟩).val else 0
    ∀ (fuel k : Nat) (rem : List Nat),
      k + fuel = s →
      (∀ i, k ≤ i → i < s → f i ∈ rem) →
      checkAutBT g L fuel ((List.range k).map f).reverse rem = true →
      L.elem (packListPerm ((List.range s).map f)) = true := by
  intro f fuel
  induction fuel with
  | zero =>
    intro k rem hk _ hbt
    have hks : k = s := by omega
    subst hks
    simpa [checkAutBT] using hbt
  | succ fuel ih =>
    intro k rem hk hrem hbt
    have hks : k < s := by omega
    have hmem : f k ∈ rem := hrem k le_rfl hks
    unfold checkAutBT at hbt
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hbt
    have hstep := hbt (f k) hmem
    have hlen : (((List.range k).map f).reverse).length = k := by simp
    rw [hlen] at hstep
    have hcompat : compatRev g k (f k) ((List.range k).map f).reverse = true := by
      refine compatRev_eq_true f k fun i hi => ?_
      have his : i < s := by omega
      simp only [f, hks, his, ↓reduceDIte]
      have hiff := hτ ⟨k, hks⟩ ⟨i, his⟩
      rw [graphOfNat_adj_iff hsym, graphOfNat_adj_iff hsym] at hiff
      cases h1 : adj8 g (τ ⟨k, hks⟩).val (τ ⟨i, his⟩).val <;>
        cases h2 : adj8 g k i <;> simp_all
    rw [hcompat] at hstep
    have hnext : checkAutBT g L fuel (f k :: ((List.range k).map f).reverse) (removeFirst (f k) rem) = true := by
      rcases hstep with h1 | h2
      · exact absurd h1.symm Bool.false_ne_true
      · exact h2
    have hacc : f k :: ((List.range k).map f).reverse = ((List.range (k + 1)).map f).reverse := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
          List.reverse_singleton, List.singleton_append]
    rw [hacc] at hnext
    refine ih (k + 1) (removeFirst (f k) rem) (by omega) (fun i hi1 hi2 => ?_) hnext
    have hne : f i ≠ f k := by
      simp only [f, hi2, hks, ↓reduceDIte]
      intro heq
      have := congrArg Fin.val (τ.injective (Fin.ext heq))
      simp at this; omega
    exact mem_removeFirst_of_ne hne (hrem i (by omega) hi2)

private def autListOk (s g : Nat) (L : List Nat) : Bool :=
  evalNat g fun g =>
  listNodup L &&
  (L.all fun c => isPermPack s c && isAutPack s g c) &&
  checkAutBT g L s [] (List.range s)

private noncomputable def permOfCode {s : ℕ} (c : ℕ) : Equiv.Perm (Fin s) :=
  if h : isPermPack s c = true then
    have hlt : ∀ i : Fin s, decPerm c i.val < s := fun i => by
      unfold isPermPack at h
      simp only [evalNat_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        decide_eq_true_eq] at h
      exact (h.2 i.val i.isLt).1
    Equiv.ofBijective (fun i : Fin s => ⟨decPerm c i.val, hlt i⟩)
      (Finite.injective_iff_bijective.1 fun a b hab => by
        unfold isPermPack at h
        simp only [evalNat_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne,
          decide_eq_true_eq] at h
        have hv : decPerm c a.val = decPerm c b.val := congrArg Fin.val hab
        rcases lt_trichotomy a.val b.val with hlt' | heq | hlt'
        · exact absurd hv.symm ((h.2 b.val b.isLt).2 a.val hlt')
        · exact Fin.ext heq
        · exact absurd hv ((h.2 a.val a.isLt).2 b.val hlt'))
  else Equiv.refl _

private lemma permOfCode_val {s c : ℕ} (h : isPermPack s c = true) (i : Fin s) :
    (permOfCode (s := s) c i).val = decPerm c i.val := by
  unfold permOfCode; simp only [h, ↓reduceDIte, Equiv.ofBijective_apply]

private lemma sum_aut_eq_list {s g : ℕ} (hs : s ≤ 8) (hsym : isSymLoopless s g = true)
    (L : List ℕ) (hok : autListOk s g L = true) (f : Equiv.Perm (Fin s) → ℤ) :
    (∑ τ ∈ (univ : Finset (Equiv.Perm (Fin s))).filter (isAut (graphOfNat s g)), f τ) =
      (L.map fun c => f (permOfCode c)).sum := by
  unfold autListOk at hok
  simp only [evalNat_eq, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨hnodup_b, hL_ok⟩, hcov⟩ := hok
  have hnodup : L.Nodup := listNodup_sound L hnodup_b
  rw [← List.sum_toFinset _ hnodup]
  have hsymG : ∀ a b : Nat, a < s → b < s → adj8 g a b = adj8 g b a := by
    unfold isSymLoopless at hsym
    simp only [evalNat_eq, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hsym
    intro a b ha hb; exact (hsym a ha).2 b hb
  have hlooG : ∀ a : Nat, a < s → adj8 g a a = false := by
    unfold isSymLoopless at hsym
    simp only [evalNat_eq, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hsym
    intro a ha; exact (hsym a ha).1
  let enc : Equiv.Perm (Fin s) → ℕ := fun τ =>
    packListPerm ((List.finRange s).map fun i => (τ i).val)
  have hinv_enc : ∀ τ : Equiv.Perm (Fin s), permOfCode (enc τ) = τ := by
    intro τ; ext i
    have hlt : ∀ x ∈ (List.finRange s).map (fun j : Fin s => (τ j).val), x < 8 := by
      intro x hx; rcases List.mem_map.1 hx with ⟨j, _, rfl⟩; have := (τ j).isLt; omega
    have hlen : ((List.finRange s).map (fun j : Fin s => (τ j).val)).length = s := by simp
    have hdec : ∀ (k : ℕ) (hk : k < s), decPerm (enc τ) k = (τ ⟨k, hk⟩).val := by
      intro k hk
      have := decPerm_packListPerm _ hlt k (by rw [hlen]; exact hk)
      simpa [enc, hk] using this
    have hpk : isPermPack s (enc τ) = true := by
      unfold isPermPack
      simp only [evalNat_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne,
        decide_eq_true_eq]
      refine ⟨?_, fun a ha => ⟨by rw [hdec a ha]; exact (τ ⟨a, ha⟩).isLt, fun b hb => ?_⟩⟩
      · have hbd : ∀ l : List Nat, (∀ x ∈ l, x < 8) → packListPerm l < 2 ^ (3 * l.length) := by
          intro l; induction l with
          | nil => intro _; simp [packListPerm]
          | cons x xs ihl =>
            intro hxl
            have hx : x < 8 := hxl x (List.mem_cons_self ..)
            have hxs := ihl (fun y hy => hxl y (List.mem_cons_of_mem _ hy))
            have hp : 2 ^ (3 * (xs.length + 1)) = 8 * 2 ^ (3 * xs.length) := by ring
            simp only [packListPerm, List.length_cons, hp]; omega
        simpa [enc, hlen] using hbd _ hlt
      · rw [hdec a ha, hdec b (by omega)]
        intro heq; have := congrArg Fin.val (τ.injective (Fin.ext heq)); simp at this; omega
    rw [permOfCode_val hpk, hdec i.val i.isLt]
  refine Finset.sum_nbij' enc permOfCode ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    have hτAut := (mem_filter.1 hτ).2
    let f : Nat → Nat := fun i => if h : i < s then (τ ⟨i, h⟩).val else 0
    have hbt := checkAutBT_sound hsym L τ hτAut s 0 (List.range s) (Nat.zero_add s)
      (fun i _ hi => List.mem_range.2 (by simp only [hi, ↓reduceDIte]; exact (τ ⟨i, hi⟩).isLt)) hcov
    have hlist : ((List.finRange s).map fun i => (τ i).val) = (List.range s).map f := by
      refine List.ext_getElem (by simp) fun i h1 _ => ?_
      have hi : i < s := by simpa using h1
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.cast_mk, f, hi, ↓reduceDIte]
    rw [List.mem_toFinset, ← elem_eq_true_iff]
    simpa [enc, hlist] using hbt
  · intro c hc
    obtain ⟨hpc, hac⟩ := hL_ok c (List.mem_toFinset.1 hc)
    refine mem_filter.2 ⟨mem_univ _, fun i j => ?_⟩
    rw [graphOfNat_adj_iff hsym, graphOfNat_adj_iff hsym, permOfCode_val hpc, permOfCode_val hpc]
    unfold isAutPack at hac
    simp only [evalNat_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hac
    have hlt_i : decPerm c i.val < s := by
      rw [← permOfCode_val hpc]; exact (permOfCode (s := s) c i).isLt
    have hlt_j : decPerm c j.val < s := by
      rw [← permOfCode_val hpc]; exact (permOfCode (s := s) c j).isLt
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · rw [hsymG _ _ hlt_i hlt_j, hac j.val j.isLt i.val hij, hsymG j.val i.val j.isLt i.isLt]
    · have : i = j := Fin.ext hij; subst this
      simp [hlooG _ hlt_i, hlooG _ i.isLt]
    · rw [hac i.val i.isLt j.val hij]
  · intro τ _; exact hinv_enc τ
  · intro c hc
    obtain ⟨hpc, _⟩ := hL_ok c (List.mem_toFinset.1 hc)
    have hbd : c < 2 ^ (3 * s) := by
      unfold isPermPack at hpc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc; exact hpc.1
    have hlist : ((List.finRange s).map fun i : Fin s => (permOfCode (s := s) c i).val) =
        (List.range s).map (decPerm c) := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      exact permOfCode_val hpc ⟨i, by simpa using h1⟩
    simp only [enc, hlist]
    exact packListPerm_decPerm_eq s c hbd
  · intro τ _; rw [hinv_enc τ]




end SymbolicBase
section
set_option maxRecDepth 100000 in
theorem chk1_eq (g sig pc : Nat) : chk1 g sig pc = chkSpec 1 g sig pc := rfl

set_option maxRecDepth 100000 in
theorem msk1_eq (pc : Nat) : msk1 pc = maskSpec 1 pc := rfl

set_option maxRecDepth 100000 in
theorem step1_eq (v I acc : Nat) : step1 v I acc = stepSpec planP1 planN1 v I acc := rfl

set_option maxRecDepth 100000 in
theorem flags1_eq (g t1 pc a : Nat) : flags1 g t1 pc a = flagsSpec 1 4 6 As1 g t1 pc a := rfl

set_option maxRecDepth 100000 in
theorem chk3_eq (g sig pc : Nat) : chk3 g sig pc = chkSpec 3 g sig pc := rfl

set_option maxRecDepth 100000 in
theorem msk3_eq (pc : Nat) : msk3 pc = maskSpec 3 pc := rfl

set_option maxRecDepth 100000 in
theorem step3_eq (v I acc : Nat) : step3 v I acc = stepSpec planP3 planN3 v I acc := rfl

set_option maxRecDepth 100000 in
theorem flags3_eq (g t1 pc a : Nat) : flags3 g t1 pc a = flagsSpec 3 3 9 As3 g t1 pc a := rfl

set_option maxRecDepth 100000 in
theorem chk5_eq (g sig pc : Nat) : chk5 g sig pc = chkSpec 5 g sig pc := rfl

set_option maxRecDepth 100000 in
theorem msk5_eq (pc : Nat) : msk5 pc = maskSpec 5 pc := rfl

set_option maxRecDepth 100000 in
theorem step5_eq (v I acc : Nat) : step5 v I acc = stepSpec planP5 planN5 v I acc := rfl

set_option maxRecDepth 100000 in
theorem flags5_eq (g t1 pc a : Nat) : flags5 g t1 pc a = flagsSpec 5 2 10 As5 g t1 pc a := rfl

set_option maxRecDepth 100000 in
theorem chk7_eq (g sig pc : Nat) : chk7 g sig pc = chkSpec 7 g sig pc := rfl

set_option maxRecDepth 100000 in
theorem msk7_eq (pc : Nat) : msk7 pc = maskSpec 7 pc := rfl

set_option maxRecDepth 100000 in
theorem step7_eq (v I acc : Nat) : step7 v I acc = stepSpec planP7 planN7 v I acc := rfl

set_option maxRecDepth 100000 in
theorem flags7_eq (g t1 pc a : Nat) : flags7 g t1 pc a = flagsSpec 7 1 8 As7 g t1 pc a := rfl

set_option maxRecDepth 100000 in
theorem cut7_eq (pp po mu rpos rneg e b0_0 b0_1 b0_2 b0_3 b0_4 b0_5 b0_6 b1_0 b1_1 b1_2 b1_3 b1_4 b1_5 b1_6 acc : Nat) :
    cut7 pp po mu rpos rneg e b0_0 b0_1 b0_2 b0_3 b0_4 b0_5 b0_6 b1_0 b1_1 b1_2 b1_3 b1_4 b1_5 b1_6 acc = cutSpec pp po mu rpos rneg e (fun i => [b0_0, b0_1, b0_2, b0_3, b0_4, b0_5, b0_6].getD i 0) (fun i => [b1_0, b1_1, b1_2, b1_3, b1_4, b1_5, b1_6].getD i 0) acc := rfl

set_option maxRecDepth 100000 in
theorem edgeU7_eq (e rr2 b0_0 b0_1 b0_2 b0_3 b0_4 b0_5 b0_6 b1_0 b1_1 b1_2 b1_3 b1_4 b1_5 b1_6 : Nat) :
    edgeU7 e rr2 b0_0 b0_1 b0_2 b0_3 b0_4 b0_5 b0_6 b1_0 b1_1 b1_2 b1_3 b1_4 b1_5 b1_6 = edgeU e rr2 (fun i => [b0_0, b0_1, b0_2, b0_3, b0_4, b0_5, b0_6].getD i 0) (fun i => [b1_0, b1_1, b1_2, b1_3, b1_4, b1_5, b1_6].getD i 0) := rfl

set_option maxRecDepth 100000 in
theorem place7_eq (g t1 : Nat) (vecs : List Nat) (cuts : List Cut2) (eap ean ebp ebn rr2 pc a acc : Nat) :
    place7 g t1 vecs cuts eap ean ebp ebn rr2 pc a acc =
      edgeStep eap ean ebp ebn (edgeU (eSpec 7 g pc 0 1) rr2 (bSpec 7 g pc a 0) (bSpec 7 g pc a 1))
        (foldAcc (fun c acc => cutSpec (Cut2.pp c) (Cut2.po c) (Cut2.mu c) (Cut2.rpos c) (Cut2.rneg c) (eSpec 7 g pc 0 1) (bSpec 7 g pc a 0) (bSpec 7 g pc a 1) acc) cuts
          (foldAcc (fun v acc => stepSpec planP7 planN7 v (flagsSpec 7 1 8 As7 g t1 pc a) acc) vecs acc)) := rfl
end

section
open Finset SimpleGraph

/-! basic arithmetic bridges -/

lemma nat_sub_cast_ge (a b : Nat) : (a : ℤ) - b ≤ ((Nat.sub a b : ℕ) : ℤ) := by
  have : Nat.sub a b = a - b := rfl
  rw [this]; omega

lemma sqd_cast (u c : Nat) : ((sqd u c : ℕ) : ℤ) = ((u : ℤ) - c) ^ 2 := by
  unfold sqd
  have h : 2 * c * u ≤ u * u + c * c := by nlinarith [sq_nonneg ((u : ℤ) - c), sq_nonneg (u - c), sq_nonneg (c - u), Nat.le_total u c]
  change (((u * u + c * c - 2 * c * u : ℕ)) : ℤ) = _
  rw [Nat.cast_sub h]; push_cast; ring

lemma sumL_eq (l : List Nat) : sumL l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumL, List.sum_cons, ih]; rfl

lemma allB_eq_true (l : List Bool) : allB l = true ↔ ∀ b ∈ l, b = true := by
  induction l with
  | nil => simp [allB]
  | cons x xs ih => simp [allB, ih]

lemma bitg_eq (g x y : Nat) : bitg g x y = (g / 2 ^ (9 * x + y)) % 2 := by
  unfold bitg
  change (g >>> (9 * x + y)) &&& 1 = _
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

lemma bitg_le (g x y : Nat) : bitg g x y = 0 ∨ bitg g x y = 1 := by
  rw [bitg_eq]; omega

lemma bitg_one_iff (g x y : Nat) : bitg g x y = 1 ↔ adj8 g x y = true := by
  rw [bitg_eq]; unfold adj8
  rw [natPow_eq]; simp

lemma bitg_eq_ite (g x y : Nat) : bitg g x y = if adj8 g x y = true then 1 else 0 := by
  by_cases h : adj8 g x y = true
  · rw [if_pos h]; exact (bitg_one_iff g x y).2 h
  · rw [if_neg h]
    rcases bitg_le g x y with h0 | h1
    · exact h0
    · exact absurd ((bitg_one_iff g x y).1 h1) h

lemma nib_lt (p i : Nat) : nib p i < 16 := by
  unfold nib
  change (p >>> (4 * i)) &&& 15 < 16
  have := @Nat.and_le_right (p >>> (4 * i)) 15
  omega

lemma dec3_eq (a i : Nat) : dec3 a i = decPerm a i := by
  unfold dec3 decPerm
  change (a >>> (3 * i)) &&& 7 = _
  rw [Nat.shiftRight_eq_div_pow, natPow_eq]
  exact Nat.and_two_pow_sub_one_eq_mod _ 3

lemma fi_packL (l : List Nat) (hl : ∀ x ∈ l, x < 1024) (a : Nat) (ha : a < l.length) :
    fi (packL l) a = l.getD a 0 := by
  unfold fi
  change (packL l >>> (10 * a)) &&& 1023 = _
  rw [Nat.shiftRight_eq_div_pow]
  have h1023 : ∀ x : Nat, x &&& 1023 = x % 1024 := fun x => Nat.and_two_pow_sub_one_eq_mod x 10
  rw [h1023]
  induction l generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    have hx := hl x (List.mem_cons_self ..)
    have hp : packL (x :: xs) = x + 1024 * packL xs := by
      change x + (packL xs <<< 10) = _
      rw [Nat.shiftLeft_eq]; ring
    rw [hp]
    cases a with
    | zero => simp; omega
    | succ b =>
      have : 2 ^ (10 * (b + 1)) = 1024 * 2 ^ (10 * b) := by rw [Nat.mul_succ, pow_add]; ring
      rw [this, ← Nat.div_div_eq_div_mul]
      have hd : (x + 1024 * packL xs) / 1024 = packL xs := by omega
      rw [hd, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) b (by simpa using ha)]
      simp

/-! accumulator folds: an invariant-style lemma -/

lemma foldAcc_ge {α : Type} (f : α → Nat → Nat) (val : α → ℤ)
    (hf : ∀ x (acc : Nat), (acc : ℤ) + val x ≤ (f x acc : ℤ)) :
    ∀ (l : List α) (acc : Nat), (acc : ℤ) + (l.map val).sum ≤ (foldAcc f l acc : ℤ) := by
  intro l
  induction l with
  | nil => intro acc; simp [foldAcc]
  | cons x xs ih =>
    intro acc
    simp only [foldAcc, List.map_cons, List.sum_cons]
    have := ih (f x acc)
    have := hf x acc
    linarith

lemma autLoop_ge (pl : Nat → Nat → Nat) (val : Nat → ℤ) :
    ∀ (l : List Nat), (∀ a ∈ l, ∀ acc : Nat, (acc : ℤ) + val a ≤ (pl a acc : ℤ)) →
      ∀ (acc : Nat), (acc : ℤ) + (l.map val).sum ≤ (autLoop pl l acc : ℤ) := by
  intro l
  induction l with
  | nil => intro _ acc; simp [autLoop]
  | cons x xs ih =>
    intro hf acc
    simp only [autLoop, evalNat_eq, List.map_cons, List.sum_cons]
    have := ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) (pl x acc)
    have := hf x (List.mem_cons_self ..) acc
    linarith
end

section
open Finset SimpleGraph
open scoped Classical

/-! placements: a placement code `pc` is nine nibbles forming a permutation of 0..8 -/

lemma permOK_spec {pc : Nat} (h : permOK pc = true) :
    ∀ i, i < 9 → nib pc i < 9 ∧ ∀ j, j < i → nib pc i ≠ nib pc j := by
  unfold permOK at h
  rw [allB_eq_true] at h
  intro i hi
  have h1 := h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  rw [Bool.and_eq_true, allB_eq_true] at h1
  refine ⟨by simpa [Nat.blt_eq] using h1.1, fun j hj => ?_⟩
  have h2 := h1.2 _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
  intro heq
  rw [heq] at h2
  simp at h2

private noncomputable def pvF (pc i : Nat) : Fin 9 := ⟨nib pc i % 9, Nat.mod_lt _ (by norm_num)⟩

lemma pvF_val {pc : Nat} (hp : permOK pc = true) {i : Nat} (hi : i < 9) : (pvF pc i).val = nib pc i :=
  Nat.mod_eq_of_lt (permOK_spec hp i hi).1

lemma pvF_inj {pc : Nat} (hp : permOK pc = true) {i j : Nat} (hi : i < 9) (hj : j < 9)
    (h : pvF pc i = pvF pc j) : i = j := by
  have hv : nib pc i = nib pc j := by rw [← pvF_val hp hi, ← pvF_val hp hj, h]
  rcases lt_trichotomy i j with hlt | heq | hlt
  · exact absurd hv.symm ((permOK_spec hp j hj).2 i hlt)
  · exact heq
  · exact absurd hv ((permOK_spec hp i hi).2 j hlt)

lemma pvF_surj {pc : Nat} (hp : permOK pc = true) (x : Fin 9) : ∃ i, i < 9 ∧ pvF pc i = x := by
  have hinj : Function.Injective (fun i : Fin 9 => pvF pc i.val) :=
    fun a b hab => Fin.ext (pvF_inj hp a.isLt b.isLt hab)
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hinj) x
  exact ⟨i.val, i.isLt, hi⟩

private noncomputable def rootE (pc : Nat) (hp : permOK pc = true) (s : Nat) (hs : s ≤ 9) : Fin s ↪ Fin 9 :=
  ⟨fun i => pvF pc i.val, fun a b hab => Fin.ext (pvF_inj hp (by omega) (by omega) hab)⟩

private noncomputable def outE (pc : Nat) (hp : permOK pc = true) (s m : Nat) (h : s + m = 9) : Fin m ↪ Fin 9 :=
  ⟨fun q => pvF pc (s + q.val), fun a b hab => Fin.ext (by
    have := pvF_inj hp (i := s + a.val) (j := s + b.val) (by omega) (by omega) hab
    omega)⟩

lemma rootE_apply (pc : Nat) (hp : permOK pc = true) (s : Nat) (hs : s ≤ 9) (i : Fin s) :
    rootE pc hp s hs i = pvF pc i.val := rfl

lemma outE_apply (pc : Nat) (hp : permOK pc = true) (s m : Nat) (h : s + m = 9) (q : Fin m) :
    outE pc hp s m h q = pvF pc (s + q.val) := rfl

lemma outE_image (pc : Nat) (hp : permOK pc = true) (s m : Nat) (h : s + m = 9) :
    univ.image (outE pc hp s m h) = (univ.image (rootE pc hp s (by omega)))ᶜ := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_compl, not_exists]
  constructor
  · rintro ⟨q, rfl⟩ i hi
    rw [rootE_apply, outE_apply] at hi
    have := pvF_inj hp (by omega) (by omega) hi
    omega
  · intro hx
    obtain ⟨k, hk, rfl⟩ := pvF_surj hp x
    by_cases hks : k < s
    · exact absurd rfl (hx ⟨k, hks⟩)
    · exact ⟨⟨k - s, by omega⟩, by rw [outE_apply]; congr 1; simp; omega⟩

lemma adj_pvF {g pc : Nat} (hsym : isSymLoopless 9 g = true) (hp : permOK pc = true)
    {i j : Nat} (hi : i < 9) (hj : j < 9) :
    (graphOfNat 9 g).Adj (pvF pc i) (pvF pc j) ↔ bitg g (nib pc i) (nib pc j) = 1 := by
  rw [graphOfNat_adj_iff hsym, pvF_val hp hi, pvF_val hp hj, bitg_one_iff]

lemma bitg_pvF {g pc : Nat} (hsym : isSymLoopless 9 g = true) (hp : permOK pc = true)
    {i j : Nat} (hi : i < 9) (hj : j < 9) :
    bitg g (nib pc i) (nib pc j) = if (graphOfNat 9 g).Adj (pvF pc i) (pvF pc j) then 1 else 0 := by
  by_cases h : (graphOfNat 9 g).Adj (pvF pc i) (pvF pc j)
  · rw [if_pos h]; exact (adj_pvF hsym hp hi hj).1 h
  · rw [if_neg h]
    rcases bitg_le g (nib pc i) (nib pc j) with h0 | h1
    · exact h0
    · exact absurd ((adj_pvF hsym hp hi hj).2 h1) h

lemma indOK_spec {s g sig pc : Nat} (hs : s ≤ 9) (hsym : isSymLoopless 9 g = true)
    (hsig : isSymLoopless s sig = true) (hp : permOK pc = true) (h : indOK s g sig pc = true) :
    ∀ i j : Fin s, (graphOfNat 9 g).Adj (rootE pc hp s hs i) (rootE pc hp s hs j) ↔
      (graphOfNat s sig).Adj i j := by
  unfold indOK at h
  rw [allB_eq_true] at h
  have key : ∀ i j : Fin s, i.val < j.val →
      ((graphOfNat 9 g).Adj (rootE pc hp s hs i) (rootE pc hp s hs j) ↔ (graphOfNat s sig).Adj i j) := by
    intro i j hij
    have h1 := h _ (List.mem_map.2 ⟨j.val, List.mem_range.2 j.isLt, rfl⟩)
    rw [allB_eq_true] at h1
    have h2 := h1 _ (List.mem_map.2 ⟨i.val, List.mem_range.2 hij, rfl⟩)
    have h3 : bitg g (nib pc i.val) (nib pc j.val) = bitg sig i.val j.val := Nat.eq_of_beq_eq_true h2
    rw [rootE_apply, rootE_apply, adj_pvF hsym hp (by omega) (by omega), h3, bitg_one_iff,
      graphOfNat_adj_iff hsig]
  intro i j
  rcases lt_trichotomy i.val j.val with hlt | heq | hlt
  · exact key i j hlt
  · have : i = j := Fin.ext heq
    subst this
    exact ⟨fun h => absurd h (SimpleGraph.irrefl _), fun h => absurd h (SimpleGraph.irrefl _)⟩
  · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm _ i j]
    exact key j i hlt

lemma chkSpec_spec {s g sig pc : Nat} (hs : s ≤ 9) (hsym : isSymLoopless 9 g = true)
    (hsig : isSymLoopless s sig = true) (h : chkSpec s g sig pc = true) :
    ∃ hp : permOK pc = true, ∀ i j : Fin s,
      (graphOfNat 9 g).Adj (rootE pc hp s hs i) (rootE pc hp s hs j) ↔ (graphOfNat s sig).Adj i j := by
  unfold chkSpec at h
  rw [Bool.and_eq_true] at h
  exact ⟨h.1, indOK_spec hs hsym hsig h.1 h.2⟩

/-! subset masks -/

private noncomputable def setMask (S : Finset (Fin 9)) : ℕ := ∑ v ∈ S, 2 ^ v.val

lemma sum_map_range (f : Nat → Nat) (s : Nat) :
    ((List.range s).map f).sum = ∑ i ∈ Finset.range s, f i := by
  induction s with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma maskSpec_eq (pc : Nat) (hp : permOK pc = true) (s : Nat) (hs : s ≤ 9) :
    maskSpec s pc = setMask (univ.image (rootE pc hp s hs)) := by
  unfold maskSpec setMask
  rw [sumL_eq, sum_map_range, Finset.sum_image (fun a _ b _ hab => (rootE pc hp s hs).injective hab),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rootE_apply, pvF_val hp (by omega)]
  change 1 <<< nib pc i.val = _
  rw [Nat.shiftLeft_eq, one_mul]

/-- automorphism-permuted roots -/
lemma rootE_perm {s a pc : Nat} (hs : s ≤ 9) (hp : permOK pc = true) (ha : isPermPack s a = true) (i : Fin s) :
    ((permOfCode (s := s) a).toEmbedding.trans (rootE pc hp s hs)) i = pvF pc (dec3 a i.val) := by
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, rootE_apply]
  rw [permOfCode_val ha, dec3_eq]

lemma dec3_lt {s a : Nat} (ha : isPermPack s a = true) {i : Nat} (hi : i < s) : dec3 a i < s := by
  have := (permOfCode (s := s) a ⟨i, hi⟩).isLt
  rw [permOfCode_val ha] at this
  rw [dec3_eq]; exact this
end

section
open Finset SimpleGraph
open scoped Classical

/-! flag codes and the natural (order-independent) flag index -/

lemma enc_congr {s d : Nat} {mf mf' : Nat → Nat} {ef ef' : Nat → Nat → Nat}
    (hm : ∀ j, j < d → mf j = mf' j) (he : ∀ i j, i < j → j < d → ef i j = ef' i j) :
    enc s d mf ef = enc s d mf' ef' := by
  have h1 : (List.range d).map (fun j => Nat.shiftLeft (mf j) (Nat.mul s j)) =
      (List.range d).map (fun j => Nat.shiftLeft (mf' j) (Nat.mul s j)) :=
    List.map_congr_left fun j hj => by rw [hm j (List.mem_range.1 hj)]
  have h2 : (List.range d).map (fun j => sumL ((List.range j).map fun i =>
        Nat.shiftLeft (ef i j) (Nat.add (Nat.mul s d) (Nat.add (Nat.div (Nat.mul j (Nat.sub j 1)) 2) i)))) =
      (List.range d).map (fun j => sumL ((List.range j).map fun i =>
        Nat.shiftLeft (ef' i j) (Nat.add (Nat.mul s d) (Nat.add (Nat.div (Nat.mul j (Nat.sub j 1)) 2) i)))) :=
    List.map_congr_left fun j hj => by
      congr 1
      exact List.map_congr_left fun i hi => by rw [he i j (List.mem_range.1 hi) (List.mem_range.1 hj)]
  unfold enc
  rw [h1, h2]

private noncomputable def tuples (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d + 1 => (tuples n d).flatMap fun l => (List.range n).map fun x => x :: l

lemma mem_tuples {n : Nat} : ∀ (d : Nat) (l : List Nat), l.length = d → (∀ x ∈ l, x < n) → l ∈ tuples n d
  | 0, l, hl, _ => by
    have : l = [] := List.length_eq_zero_iff.1 hl
    subst this; simp [tuples]
  | d + 1, [], hl, _ => by simp at hl
  | d + 1, x :: l', hl, hx => by
    simp only [tuples, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨l', mem_tuples d l' (by simpa using hl) (fun y hy => hx y (List.mem_cons_of_mem _ hy)),
      x, hx x (List.mem_cons_self ..), rfl⟩

private noncomputable def swapF (a b j : Nat) : Nat := if j = a then b else if j = b then a else j

private noncomputable def pidx (i j : Nat) : Nat := j * (j - 1) / 2 + i

private noncomputable def efun (el : List Nat) (i j : Nat) : Nat := el.getD (pidx (min i j) (max i j)) 0

private noncomputable def t1Inv (s d tw t1 : Nat) : Bool :=
  (tuples (2 ^ s) d).all fun ml => (tuples 2 (d * (d - 1) / 2)).all fun el =>
    (List.range d).all fun b => (List.range b).all fun a =>
      lk tw t1 (enc s d (fun j => ml.getD (swapF a b j) 0) (fun i j => efun el (swapF a b i) (swapF a b j)))
        == lk tw t1 (enc s d (fun j => ml.getD j 0) (efun el))

lemma getD_map_range (f : Nat → Nat) (n k : Nat) (hk : k < n) : ((List.range n).map f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

private noncomputable def pairI (k : Nat) : Nat := [0, 0, 1, 0, 1, 2].getD k 0
private noncomputable def pairJ (k : Nat) : Nat := [1, 2, 2, 3, 3, 3].getD k 0

lemma pair_ok : ∀ mx, mx < 4 → ∀ mn, mn < mx → pairI (pidx mn mx) = mn ∧ pairJ (pidx mn mx) = mx := by
  decide

lemma pidx_lt {d mn mx : Nat} (hd : d ≤ 4) (h1 : mn < mx) (h2 : mx < d) : pidx mn mx < d * (d - 1) / 2 := by
  unfold pidx
  interval_cases d <;> interval_cases mx <;> interval_cases mn <;> simp

lemma swapF_lt {a b j d : Nat} (ha : a < d) (hb : b < d) (hj : j < d) : swapF a b j < d := by
  unfold swapF; split_ifs <;> omega

lemma swapF_inj {a b i j : Nat} (h : swapF a b i = swapF a b j) : i = j := by
  unfold swapF at h; split_ifs at h <;> omega

lemma t1Inv_swap {s d tw t1 : Nat} (hd : d ≤ 4) (h : t1Inv s d tw t1 = true) (mf : Nat → Nat)
    (ef : Nat → Nat → Nat) (hm : ∀ j, j < d → mf j < 2 ^ s) (he : ∀ i j, ef i j < 2)
    (hes : ∀ i j, ef i j = ef j i) (a b : Nat) (hab : a < b) (hb : b < d) :
    lk tw t1 (enc s d (fun j => mf (swapF a b j)) (fun i j => ef (swapF a b i) (swapF a b j))) =
      lk tw t1 (enc s d mf ef) := by
  set ml : List Nat := (List.range d).map mf with hml
  set el : List Nat := (List.range (d * (d - 1) / 2)).map (fun k => ef (pairI k) (pairJ k)) with hel
  have hmlm : ml ∈ tuples (2 ^ s) d := mem_tuples d ml (by simp [hml]) (by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact hm j (List.mem_range.1 hj))
  have helm : el ∈ tuples 2 (d * (d - 1) / 2) := mem_tuples _ el (by simp [hel]) (by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact he _ _)
  unfold t1Inv at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have hh := h ml hmlm el helm b hb a hab
  have hef : ∀ x y, x < d → y < d → x ≠ y → efun el x y = ef x y := by
    intro x y hx hy hxy
    unfold efun
    rcases Nat.lt_or_gt_of_ne hxy with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le, hel, getD_map_range _ _ _ (pidx_lt hd hlt hy),
        (pair_ok y (by omega) x hlt).1, (pair_ok y (by omega) x hlt).2]
    · rw [min_eq_right hgt.le, max_eq_left hgt.le, hel, getD_map_range _ _ _ (pidx_lt hd hgt hx),
        (pair_ok x (by omega) y hgt).1, (pair_ok x (by omega) y hgt).2, hes]
  have e1 : enc s d (fun j => ml.getD (swapF a b j) 0) (fun i j => efun el (swapF a b i) (swapF a b j)) =
      enc s d (fun j => mf (swapF a b j)) (fun i j => ef (swapF a b i) (swapF a b j)) :=
    enc_congr (fun j hj => by
        show ml.getD (swapF a b j) 0 = mf (swapF a b j)
        rw [hml, getD_map_range _ _ _ (swapF_lt (by omega) hb hj)])
      (fun i j hij hj => hef _ _ (swapF_lt (by omega) hb (by omega)) (swapF_lt (by omega) hb hj)
        (fun hc => by have := swapF_inj hc; omega))
  have e2 : enc s d (fun j => ml.getD j 0) (efun el) = enc s d mf ef :=
    enc_congr (fun j hj => by
        show ml.getD j 0 = mf j
        rw [hml, getD_map_range _ _ _ hj])
      (fun i j hij hj => hef i j (by omega) hj (by omega))
  rw [e1, e2] at hh
  exact hh

/-- adjacency bit of `x` towards root `i` -/
private noncomputable def bN {N s : ℕ} (H : SimpleGraph (Fin N)) (r : Fin s ↪ Fin N) (x : Fin N) (i : Nat) : Nat :=
  if h : i < s then (if H.Adj x (r ⟨i, h⟩) then 1 else 0) else 0

private noncomputable def codeN {N s d : ℕ} (H : SimpleGraph (Fin N)) (r : Fin s ↪ Fin N) (q : Fin d ↪ Fin N) : Nat :=
  enc s d (fun j => if h : j < d then mOf s (bN H r (q ⟨j, h⟩)) else 0)
    (fun i j => if h : i < d ∧ j < d then (if H.Adj (q ⟨i, h.1⟩) (q ⟨j, h.2⟩) then 1 else 0) else 0)

lemma mOf_lt (s : Nat) (bf : Nat → Nat) (hb : ∀ i, bf i ≤ 1) : mOf s bf < 2 ^ s := by
  unfold mOf
  rw [sumL_eq, sum_map_range]
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : Nat.shiftLeft (bf n) n ≤ 2 ^ n := by
      change bf n <<< n ≤ _
      rw [Nat.shiftLeft_eq]
      calc bf n * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ (hb n)
        _ = 2 ^ n := one_mul _
    omega

lemma bN_le {N s : ℕ} (H : SimpleGraph (Fin N)) (r : Fin s ↪ Fin N) (x : Fin N) (i : Nat) : bN H r x i ≤ 1 := by
  unfold bN; split_ifs <;> omega

lemma swap_val {d : ℕ} (x y j : Fin d) : (Equiv.swap x y j).val = swapF x.val y.val j.val := by
  rw [Equiv.swap_apply_def]; unfold swapF
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

lemma swapF_comm (a b j : Nat) : swapF a b j = swapF b a j := by
  unfold swapF; split_ifs <;> omega

lemma codeN_swap {N s d tw t1 : ℕ} (hd : d ≤ 4) (h : t1Inv s d tw t1 = true) (H : SimpleGraph (Fin N))
    (r : Fin s ↪ Fin N) (q : Fin d ↪ Fin N) (x y : Fin d) (hxy : x ≠ y) :
    lk tw t1 (codeN H r ((Equiv.swap x y).toEmbedding.trans q)) = lk tw t1 (codeN H r q) := by
  wlog hlt : x.val < y.val generalizing x y
  · have hne : y.val ≠ x.val := fun hc => hxy (Fin.ext hc.symm)
    rw [Equiv.swap_comm]
    exact this y x (Ne.symm hxy) (by omega)
  have key := t1Inv_swap hd h
    (fun j => if h : j < d then mOf s (bN H r (q ⟨j, h⟩)) else 0)
    (fun i j => if h : i < d ∧ j < d then (if H.Adj (q ⟨i, h.1⟩) (q ⟨j, h.2⟩) then 1 else 0) else 0)
    (fun j hj => by simp only [hj, ↓reduceDIte]; exact mOf_lt s _ (bN_le H r _))
    (fun i j => by split_ifs <;> omega)
    (fun i j => by
      by_cases hc : i < d ∧ j < d
      · rw [dif_pos hc, dif_pos ⟨hc.2, hc.1⟩, SimpleGraph.adj_comm]
      · rw [dif_neg hc, dif_neg (fun hc' => hc ⟨hc'.2, hc'.1⟩)])
    x.val y.val hlt y.isLt
  refine Eq.trans ?_ key
  unfold codeN
  congr 1
  refine enc_congr (fun j hj => ?_) (fun i j hij hj => ?_)
  · have hs : swapF x.val y.val j < d := swapF_lt x.isLt y.isLt hj
    simp only [hj, hs, ↓reduceDIte, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    have : Equiv.swap x y ⟨j, hj⟩ = ⟨swapF x.val y.val j, hs⟩ := Fin.ext (swap_val x y ⟨j, hj⟩)
    rw [this]
  · have hi : i < d := by omega
    have hsi : swapF x.val y.val i < d := swapF_lt x.isLt y.isLt hi
    have hsj : swapF x.val y.val j < d := swapF_lt x.isLt y.isLt hj
    simp only [hi, hj, hsi, hsj, and_self, ↓reduceDIte, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    have h1 : Equiv.swap x y ⟨i, hi⟩ = ⟨swapF x.val y.val i, hsi⟩ := Fin.ext (swap_val x y ⟨i, hi⟩)
    have h2 : Equiv.swap x y ⟨j, hj⟩ = ⟨swapF x.val y.val j, hsj⟩ := Fin.ext (swap_val x y ⟨j, hj⟩)
    rw [h1, h2]

lemma codeN_perm {N s d tw t1 : ℕ} (hd : d ≤ 4) (h : t1Inv s d tw t1 = true) (H : SimpleGraph (Fin N))
    (r : Fin s ↪ Fin N) (ρ : Equiv.Perm (Fin d)) :
    ∀ q : Fin d ↪ Fin N, lk tw t1 (codeN H r (ρ.toEmbedding.trans q)) = lk tw t1 (codeN H r q) := by
  refine Equiv.Perm.swap_induction_on ρ (fun q => ?_) (fun f x y hxy ih q => ?_)
  · congr 2
  · have : (Equiv.swap x y * f).toEmbedding.trans q = f.toEmbedding.trans ((Equiv.swap x y).toEmbedding.trans q) := by
      ext i; simp [Equiv.Perm.mul_apply]
    rw [this, ih, codeN_swap hd h H r q x y hxy]

lemma emb_same_image {N d : ℕ} (q q' : Fin d ↪ Fin N) (h : univ.image q' = univ.image q) :
    ∃ ρ : Equiv.Perm (Fin d), q' = ρ.toEmbedding.trans q := by
  have hr : Set.range q' = Set.range q := by
    have := congrArg (fun S : Finset (Fin N) => (S : Set (Fin N))) h
    simpa using this
  let ρ : Equiv.Perm (Fin d) :=
    (Equiv.ofInjective q' q'.injective).trans ((Equiv.setCongr hr).trans (Equiv.ofInjective q q.injective).symm)
  refine ⟨ρ, DFunLike.ext _ _ fun i => ?_⟩
  show q' i = q ((Equiv.ofInjective q q.injective).symm ((Equiv.setCongr hr) (Equiv.ofInjective q' q'.injective i)))
  rw [Equiv.apply_ofInjective_symm q.injective]
  simp

/-- the natural flag index of the flag (r, A): independent of the order of A -/
private noncomputable def natIdx {N s : ℕ} (d tw t1 : ℕ) (H : SimpleGraph (Fin N)) (r : Fin s ↪ Fin N)
    (A : Finset (Fin N)) : ℕ :=
  if h : ∃ q : Fin d ↪ Fin N, univ.image q = A then lk tw t1 (codeN H r (Classical.choose h)) else 0

lemma natIdx_eq {N s d tw t1 : ℕ} (hd : d ≤ 4) (h : t1Inv s d tw t1 = true) (H : SimpleGraph (Fin N))
    (r : Fin s ↪ Fin N) (q : Fin d ↪ Fin N) :
    natIdx d tw t1 H r (univ.image q) = lk tw t1 (codeN H r q) := by
  have hex : ∃ q' : Fin d ↪ Fin N, univ.image q' = univ.image q := ⟨q, rfl⟩
  unfold natIdx
  rw [dif_pos hex]
  obtain ⟨ρ, hρ⟩ := emb_same_image q (Classical.choose hex) (Classical.choose_spec hex)
  rw [hρ, codeN_perm hd h]

lemma codeN_comap {M N s d : ℕ} (H : SimpleGraph (Fin N)) (g : Fin M ↪ Fin N) (r : Fin s ↪ Fin M)
    (q : Fin d ↪ Fin M) : codeN (H.comap g) r q = codeN H (r.trans g) (q.trans g) := by
  unfold codeN bN
  simp only [comap_adj, Function.Embedding.trans_apply]

lemma natIdx_comap {M N s d tw t1 : ℕ} (hd : d ≤ 4) (h : t1Inv s d tw t1 = true) (H : SimpleGraph (Fin N))
    (g : Fin M ↪ Fin N) (r : Fin s ↪ Fin M) (S : Finset (Fin M)) :
    natIdx d tw t1 (H.comap g) r S = natIdx d tw t1 H (r.trans g) (S.image g) := by
  by_cases hex : ∃ q : Fin d ↪ Fin M, univ.image q = S
  · obtain ⟨q, rfl⟩ := hex
    have : (univ.image q).image g = univ.image (q.trans g) := by
      rw [Finset.image_image]; rfl
    rw [this, natIdx_eq hd h, natIdx_eq hd h, codeN_comap]
  · have hex' : ¬ ∃ q : Fin d ↪ Fin N, univ.image q = S.image g := by
      rintro ⟨q', hq'⟩
      apply hex
      have hmem : ∀ j : Fin d, ∃ x : Fin M, x ∈ S ∧ g x = q' j := by
        intro j
        have : q' j ∈ S.image g := by rw [← hq']; exact mem_image_of_mem _ (mem_univ _)
        simpa using this
      choose f hf1 hf2 using hmem
      refine ⟨⟨f, fun a b hab => q'.injective (by rw [← hf2 a, ← hf2 b, hab])⟩, ?_⟩
      ext x
      simp only [mem_image, mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨j, rfl⟩; exact hf1 j
      · intro hx
        have : g x ∈ univ.image q' := by rw [hq']; exact mem_image_of_mem _ hx
        obtain ⟨j, _, hj⟩ := mem_image.1 this
        exact ⟨j, g.injective (by show g (f j) = g x; rw [hf2 j, hj])⟩
    unfold natIdx
    rw [dif_neg hex, dif_neg hex']
end

section
/-! combinatorial data of the marginal (zeta) form; no classical instances here: everything is kernel-decidable -/

private noncomputable def fsOf (m : ℕ) (A : List ℕ) : Finset (Fin m) := Finset.univ.filter (fun i => i.val ∈ A)

private noncomputable def idxOf (m : ℕ) (As : List (List ℕ)) (J : List ℕ) : List ℕ :=
  (List.range As.length).filter (fun a => fsOf m J ⊆ fsOf m (As.getD a []))

private noncomputable def planOf (m K off : ℕ) (bet : ℕ → ℕ) (As Js : List (List ℕ)) : List (ℕ × ℕ × List ℕ) :=
  Js.map fun J => (K * bet (fsOf m J).card, (idxOf m As J).length * off, idxOf m As J)

/-- Marginal form of the SOS quadratic form: if `w t = ∑_j C(t,j) β_j` for `t ≤ d`, then
`∑_{A,B} w |A ∩ B| c_A c_B = ∑_J β_|J| (∑_{A ⊇ J} c_A)^2` (A, B d-subsets of T, J ⊆ T). -/
theorem zeta_identity {α : Type*} [DecidableEq α] (d : ℕ) (w β : ℕ → ℤ)
    (hw : ∀ t ≤ d, w t = ∑ j ∈ Finset.range (t + 1), (t.choose j : ℤ) * β j)
    (c : Finset α → ℤ) (T : Finset α) :
    (∑ p ∈ T.powersetCard d ×ˢ T.powersetCard d, w (p.1 ∩ p.2).card * (c p.1 * c p.2)) =
      ∑ J ∈ T.powerset, β J.card * (∑ A ∈ (T.powersetCard d).filter (fun A => J ⊆ A), c A) ^ 2 := by
  have hR : ∀ J ∈ T.powerset, β J.card * (∑ A ∈ (T.powersetCard d).filter (fun A => J ⊆ A), c A) ^ 2 =
      ∑ p ∈ T.powersetCard d ×ˢ T.powersetCard d, if J ⊆ p.1 ∩ p.2 then β J.card * (c p.1 * c p.2) else 0 := by
    intro J _
    rw [pow_two, Finset.sum_filter, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hA : J ⊆ A <;> by_cases hB : J ⊆ B <;> simp [hA, hB, Finset.subset_inter_iff]
  rw [Finset.sum_congr rfl hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hA, hB⟩ := Finset.mem_product.1 hp
  have hsubT : p.1 ∩ p.2 ⊆ T := Finset.inter_subset_left.trans (Finset.mem_powersetCard.1 hA).1
  have hcard : (p.1 ∩ p.2).card ≤ d :=
    (Finset.card_le_card Finset.inter_subset_left).trans (Finset.mem_powersetCard.1 hA).2.le
  rw [← Finset.sum_filter]
  have hf : T.powerset.filter (fun J => J ⊆ p.1 ∩ p.2) = (p.1 ∩ p.2).powerset := by
    ext J; simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hsubT, h⟩⟩
  rw [hf, ← Finset.sum_mul, Finset.sum_powerset_apply_card β, hw _ hcard]
  simp [nsmul_eq_mul]

/-- the coefficients used by the kernel evaluator -/
private noncomputable def betaC : Nat → Nat → Int
  | 1, 0 => Int.ofNat 17
  | 1, 1 => Int.negSucc 15
  | 2, 0 => Int.ofNat 1224
  | 2, 1 => Int.negSucc 1151
  | 2, 2 => Int.ofNat 1088
  | 3, 0 => Int.ofNat 209304
  | 3, 1 => Int.negSucc 196991
  | 3, 2 => Int.ofNat 186048
  | 3, 3 => Int.negSucc 176255
  | 4, 0 => Int.ofNat 66977280
  | 4, 1 => Int.negSucc 63037439
  | 4, 2 => Int.ofNat 59535360
  | 4, 3 => Int.negSucc 56401919
  | 4, 4 => Int.ofNat 53581824
  | _, _ => 0

private noncomputable def wCoeff9 (d t : ℕ) : ℤ :=
  ((Nat.factorial d * Nat.factorial d * Nat.factorial t * Nat.descFactorial (16 + d) (d - t) : ℕ) : ℤ)

theorem betaC_ok : ∀ d ∈ [1, 2, 3, 4], ∀ t ∈ List.range (d + 1),
    wCoeff9 d t = ((List.range (t + 1)).map fun j => (t.choose j : ℤ) * betaC d j).sum := by
  decide +kernel

private noncomputable def AsOK (m d : ℕ) (As : List (List ℕ)) : Prop :=
  (As.map (fsOf m)).Nodup ∧ (As.map (fsOf m)).toFinset = (Finset.univ : Finset (Fin m)).powersetCard d

private noncomputable instance (m d : ℕ) (As : List (List ℕ)) : Decidable (AsOK m d As) := by unfold AsOK; infer_instance

private noncomputable def JsOK (m d : ℕ) (JsP JsN : List (List ℕ)) : Prop :=
  ((JsP ++ JsN).map (fsOf m)).Nodup ∧
  ((JsP ++ JsN).map (fsOf m)).toFinset = (Finset.univ : Finset (Fin m)).powerset.filter (fun J => J.card ≤ d) ∧
  (JsP.all fun J => decide (0 ≤ betaC d (fsOf m J).card)) = true ∧
  (JsN.all fun J => decide (betaC d (fsOf m J).card ≤ 0)) = true

private noncomputable instance (m d : ℕ) (JsP JsN : List (List ℕ)) : Decidable (JsOK m d JsP JsN) := by unfold JsOK; infer_instance

private noncomputable def betaAbs (d j : ℕ) : ℕ := (betaC d j).natAbs

lemma sum_eq_list_map {β : Type} [DecidableEq β] (L : List (List ℕ)) (f : List ℕ → β) (T : Finset β) (g : β → ℤ)
    (hnodup : (L.map f).Nodup) (hto : (L.map f).toFinset = T) :
    (∑ S ∈ T, g S) = (L.map fun x => g (f x)).sum := by
  rw [← hto, List.sum_toFinset _ hnodup, List.map_map]; rfl

lemma sum_filter_map {α : Type} (l : List α) (p : α → Bool) (f : α → ℤ) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hp : p x
    · simp [List.filter_cons, hp, ih]
    · simp [List.filter_cons, hp, ih]

lemma planS_planOf (f : ℕ → ℕ) (m K off : ℕ) (bet : ℕ → ℕ) (As : List (List ℕ)) :
    ∀ Js : List (List ℕ), (planS f (planOf m K off bet As Js) : ℤ) =
      (Js.map fun J => ((K * bet (fsOf m J).card : ℕ) : ℤ) *
        (((sumL ((idxOf m As J).map f) : ℕ) : ℤ) - (((idxOf m As J).length * off : ℕ) : ℤ)) ^ 2).sum := by
  intro Js
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    have : planOf m K off bet As (J :: Js) =
        (K * bet (fsOf m J).card, (idxOf m As J).length * off, idxOf m As J) :: planOf m K off bet As Js := rfl
    rw [this]
    simp only [planS, List.map_cons, List.sum_cons]
    rw [← ih, ← sqd_cast]
    change (((K * bet (fsOf m J).card) * sqd _ _ + planS f _ : ℕ) : ℤ) = _
    push_cast; ring
end

section
open Finset

lemma list_sum_map_range {M : Type} [AddCommMonoid M] (f : Nat → M) (s : Nat) :
    ((List.range s).map f).sum = ∑ i ∈ Finset.range s, f i := by
  induction s with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma list_sum_map_neg {α : Type} (l : List α) (F : α → ℤ) :
    (l.map fun J => -F J).sum = -(l.map F).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma wCoeff_beta {d : ℕ} (hd : d ∈ [1, 2, 3, 4]) (t : ℕ) (ht : t ≤ d) :
    wCoeff d t = ∑ j ∈ Finset.range (t + 1), (t.choose j : ℤ) * betaC d j := by
  have h := betaC_ok d hd t (List.mem_range.2 (by omega))
  rw [list_sum_map_range] at h
  exact h

lemma list_map_eq_range {α β : Type} (l : List α) (dflt : α) (F : α → β) :
    l.map F = (List.range l.length).map fun a => F (l.getD a dflt) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    congr 1
    simp only [List.length_map] at h1
    simp [List.getD_eq_getElem?_getD, h1]

lemma inner_sum {m d : ℕ} (As : List (List ℕ)) (hAs : AsOK m d As) (x : Finset (Fin m) → ℤ) (J : List ℕ) :
    (∑ A ∈ ((univ : Finset (Fin m)).powersetCard d).filter (fun A => fsOf m J ⊆ A), x A) =
      ((idxOf m As J).map fun a => x (fsOf m (As.getD a []))).sum := by
  rw [Finset.sum_filter,
    sum_eq_list_map As (fsOf m) _ (fun S => if fsOf m J ⊆ S then x S else 0) hAs.1 hAs.2,
    list_map_eq_range As [] (fun A => if fsOf m J ⊆ fsOf m A then x (fsOf m A) else 0)]
  unfold idxOf
  rw [sum_filter_map]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  by_cases h : fsOf m J ⊆ fsOf m (As.getD a []) <;> simp [h]

lemma zeta_plan {m d : ℕ} (hd : d ∈ [1, 2, 3, 4]) (As JsP JsN : List (List ℕ)) (hAs : AsOK m d As)
    (hJs : JsOK m d JsP JsN) (x : Finset (Fin m) → ℤ) :
    (∑ p ∈ (univ : Finset (Fin m)).powersetCard d ×ˢ (univ : Finset (Fin m)).powersetCard d,
        wCoeff d (p.1 ∩ p.2).card * (x p.1 * x p.2)) =
      (JsP.map fun J => (betaAbs d (fsOf m J).card : ℤ) *
          (((idxOf m As J).map fun a => x (fsOf m (As.getD a []))).sum) ^ 2).sum -
      (JsN.map fun J => (betaAbs d (fsOf m J).card : ℤ) *
          (((idxOf m As J).map fun a => x (fsOf m (As.getD a []))).sum) ^ 2).sum := by
  rw [zeta_identity d (wCoeff d) (betaC d) (fun t ht => wCoeff_beta hd t ht) x univ]
  have hfilt : (∑ J ∈ (univ : Finset (Fin m)).powerset.filter (fun J => J.card ≤ d),
        betaC d J.card * (∑ A ∈ ((univ : Finset (Fin m)).powersetCard d).filter (fun A => J ⊆ A), x A) ^ 2) =
      ∑ J ∈ (univ : Finset (Fin m)).powerset,
        betaC d J.card * (∑ A ∈ ((univ : Finset (Fin m)).powersetCard d).filter (fun A => J ⊆ A), x A) ^ 2 := by
    refine Finset.sum_filter_of_ne fun J _ hne => ?_
    by_contra hc
    apply hne
    have hemp : ((univ : Finset (Fin m)).powersetCard d).filter (fun A => J ⊆ A) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun A hA hJA => hc ?_
      exact (Finset.card_le_card hJA).trans (Finset.mem_powersetCard.1 hA).2.le
    rw [hemp]; simp
  rw [← hfilt, sum_eq_list_map (JsP ++ JsN) (fsOf m) _ _ hJs.1 hJs.2.1, List.map_append, List.sum_append]
  have hP : ∀ J ∈ JsP, betaC d (fsOf m J).card = (betaAbs d (fsOf m J).card : ℤ) := by
    intro J hJ
    have := List.all_eq_true.1 hJs.2.2.1 J hJ
    unfold betaAbs
    rw [Int.natAbs_of_nonneg (by simpa using this)]
  have hN : ∀ J ∈ JsN, betaC d (fsOf m J).card = -(betaAbs d (fsOf m J).card : ℤ) := by
    intro J hJ
    have := List.all_eq_true.1 hJs.2.2.2 J hJ
    unfold betaAbs
    rw [Int.ofNat_natAbs_of_nonpos (by simpa using this)]; ring
  have e1 : (JsP.map fun J => betaC d (fsOf m J).card *
        (∑ A ∈ ((univ : Finset (Fin m)).powersetCard d).filter (fun A => fsOf m J ⊆ A), x A) ^ 2) =
      JsP.map fun J => (betaAbs d (fsOf m J).card : ℤ) *
          (((idxOf m As J).map fun a => x (fsOf m (As.getD a []))).sum) ^ 2 :=
    List.map_congr_left fun J hJ => by rw [hP J hJ, inner_sum As hAs]
  have e2 : (JsN.map fun J => betaC d (fsOf m J).card *
        (∑ A ∈ ((univ : Finset (Fin m)).powersetCard d).filter (fun A => fsOf m J ⊆ A), x A) ^ 2) =
      JsN.map fun J => -((betaAbs d (fsOf m J).card : ℤ) *
          (((idxOf m As J).map fun a => x (fsOf m (As.getD a []))).sum) ^ 2) :=
    List.map_congr_left fun J hJ => by rw [hN J hJ, inner_sum As hAs]; ring
  rw [e1, e2, list_sum_map_neg]
  ring

private noncomputable def AsV (m d : ℕ) (As : List (List ℕ)) : Prop := ∀ A ∈ As, A.length = d ∧ A.Nodup ∧ ∀ x ∈ A, x < m

private noncomputable instance (m d : ℕ) (As : List (List ℕ)) : Decidable (AsV m d As) := by unfold AsV; infer_instance
end

section
set_option maxRecDepth 100000 in
private noncomputable def JsP1 : List (List Nat) := [[], [0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [0, 7], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [3, 4], [3, 5], [3, 6], [3, 7], [4, 5], [4, 6], [4, 7], [5, 6], [5, 7], [6, 7], [0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 2, 6], [0, 1, 2, 7], [0, 1, 3, 4], [0, 1, 3, 5], [0, 1, 3, 6], [0, 1, 3, 7], [0, 1, 4, 5], [0, 1, 4, 6], [0, 1, 4, 7], [0, 1, 5, 6], [0, 1, 5, 7], [0, 1, 6, 7], [0, 2, 3, 4], [0, 2, 3, 5], [0, 2, 3, 6], [0, 2, 3, 7], [0, 2, 4, 5], [0, 2, 4, 6], [0, 2, 4, 7], [0, 2, 5, 6], [0, 2, 5, 7], [0, 2, 6, 7], [0, 3, 4, 5], [0, 3, 4, 6], [0, 3, 4, 7], [0, 3, 5, 6], [0, 3, 5, 7], [0, 3, 6, 7], [0, 4, 5, 6], [0, 4, 5, 7], [0, 4, 6, 7], [0, 5, 6, 7], [1, 2, 3, 4], [1, 2, 3, 5], [1, 2, 3, 6], [1, 2, 3, 7], [1, 2, 4, 5], [1, 2, 4, 6], [1, 2, 4, 7], [1, 2, 5, 6], [1, 2, 5, 7], [1, 2, 6, 7], [1, 3, 4, 5], [1, 3, 4, 6], [1, 3, 4, 7], [1, 3, 5, 6], [1, 3, 5, 7], [1, 3, 6, 7], [1, 4, 5, 6], [1, 4, 5, 7], [1, 4, 6, 7], [1, 5, 6, 7], [2, 3, 4, 5], [2, 3, 4, 6], [2, 3, 4, 7], [2, 3, 5, 6], [2, 3, 5, 7], [2, 3, 6, 7], [2, 4, 5, 6], [2, 4, 5, 7], [2, 4, 6, 7], [2, 5, 6, 7], [3, 4, 5, 6], [3, 4, 5, 7], [3, 4, 6, 7], [3, 5, 6, 7], [4, 5, 6, 7]]

set_option maxRecDepth 100000 in
private noncomputable def JsN1 : List (List Nat) := [[0], [1], [2], [3], [4], [5], [6], [7], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 3, 4], [0, 3, 5], [0, 3, 6], [0, 3, 7], [0, 4, 5], [0, 4, 6], [0, 4, 7], [0, 5, 6], [0, 5, 7], [0, 6, 7], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 3, 7], [1, 4, 5], [1, 4, 6], [1, 4, 7], [1, 5, 6], [1, 5, 7], [1, 6, 7], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 3, 7], [2, 4, 5], [2, 4, 6], [2, 4, 7], [2, 5, 6], [2, 5, 7], [2, 6, 7], [3, 4, 5], [3, 4, 6], [3, 4, 7], [3, 5, 6], [3, 5, 7], [3, 6, 7], [4, 5, 6], [4, 5, 7], [4, 6, 7], [5, 6, 7]]

set_option maxRecDepth 100000 in
theorem AsOK1 : AsOK 8 4 As1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem AsV1 : AsV 8 4 As1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem JsOK1 : JsOK 8 4 JsP1 JsN1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem planP1_eq : planP1 = planOf 8 KK1 524288 (betaAbs 4) As1 JsP1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem planN1_eq : planN1 = planOf 8 KK1 524288 (betaAbs 4) As1 JsN1 := by decide +kernel

set_option maxRecDepth 100000 in
private noncomputable def JsP3 : List (List Nat) := [[], [0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [1, 2], [1, 3], [1, 4], [1, 5], [2, 3], [2, 4], [2, 5], [3, 4], [3, 5], [4, 5]]

set_option maxRecDepth 100000 in
private noncomputable def JsN3 : List (List Nat) := [[0], [1], [2], [3], [4], [5], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 3, 4], [0, 3, 5], [0, 4, 5], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 3, 4], [1, 3, 5], [1, 4, 5], [2, 3, 4], [2, 3, 5], [2, 4, 5], [3, 4, 5]]

set_option maxRecDepth 100000 in
theorem AsOK3 : AsOK 6 3 As3 := by decide +kernel

set_option maxRecDepth 100000 in
theorem AsV3 : AsV 6 3 As3 := by decide +kernel

set_option maxRecDepth 100000 in
theorem JsOK3 : JsOK 6 3 JsP3 JsN3 := by decide +kernel

set_option maxRecDepth 100000 in
theorem planP3_eq : planP3 = planOf 6 KK3 524288 (betaAbs 3) As3 JsP3 := by decide +kernel

set_option maxRecDepth 100000 in
theorem planN3_eq : planN3 = planOf 6 KK3 524288 (betaAbs 3) As3 JsN3 := by decide +kernel

set_option maxRecDepth 100000 in
private noncomputable def JsP5 : List (List Nat) := [[], [0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]

set_option maxRecDepth 100000 in
private noncomputable def JsN5 : List (List Nat) := [[0], [1], [2], [3]]

set_option maxRecDepth 100000 in
theorem AsOK5 : AsOK 4 2 As5 := by decide +kernel

set_option maxRecDepth 100000 in
theorem AsV5 : AsV 4 2 As5 := by decide +kernel

set_option maxRecDepth 100000 in
theorem JsOK5 : JsOK 4 2 JsP5 JsN5 := by decide +kernel

set_option maxRecDepth 100000 in
theorem planP5_eq : planP5 = planOf 4 KK5 524288 (betaAbs 2) As5 JsP5 := by decide +kernel

set_option maxRecDepth 100000 in
theorem planN5_eq : planN5 = planOf 4 KK5 524288 (betaAbs 2) As5 JsN5 := by decide +kernel

set_option maxRecDepth 100000 in
private noncomputable def JsP7 : List (List Nat) := [[]]

set_option maxRecDepth 100000 in
private noncomputable def JsN7 : List (List Nat) := [[0], [1]]

set_option maxRecDepth 100000 in
theorem AsOK7 : AsOK 2 1 As7 := by decide +kernel

set_option maxRecDepth 100000 in
theorem AsV7 : AsV 2 1 As7 := by decide +kernel

set_option maxRecDepth 100000 in
theorem JsOK7 : JsOK 2 1 JsP7 JsN7 := by decide +kernel

set_option maxRecDepth 100000 in
theorem planP7_eq : planP7 = planOf 2 KK7 524288 (betaAbs 1) As7 JsP7 := by decide +kernel

set_option maxRecDepth 100000 in
theorem planN7_eq : planN7 = planOf 2 KK7 524288 (betaAbs 1) As7 JsN7 := by decide +kernel
end

section
open Finset SimpleGraph
open scoped Classical

lemma sum_powersetCard_image {m d : ℕ} (rem : Fin m ↪ Fin 9) (S : Finset (Fin 9))
    (himg : Finset.univ.image rem = Sᶜ) (F : Finset (Fin 9) → Finset (Fin 9) → ℤ) :
    (∑ p ∈ Sᶜ.powersetCard d ×ˢ Sᶜ.powersetCard d, F p.1 p.2) =
      ∑ p ∈ (univ : Finset (Fin m)).powersetCard d ×ˢ (univ : Finset (Fin m)).powersetCard d,
        F (p.1.image rem) (p.2.image rem) := by
  have hbij1 : ∀ A ∈ Sᶜ.powersetCard d,
      ∃ A0 ∈ (univ : Finset (Fin m)).powersetCard d, A0.image rem = A := by
    intro A hA
    rcases mem_powersetCard.1 hA with ⟨hsub, hcard⟩
    let A0 : Finset (Fin m) := univ.filter fun i => rem i ∈ A
    have hA0 : A0.image rem = A := by
      ext y; simp only [mem_image, mem_filter, mem_univ, true_and, A0]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hy; rcases mem_image.1 (himg.symm ▸ hsub hy) with ⟨i, _, rfl⟩; exact ⟨i, hy, rfl⟩
    refine ⟨A0, mem_powersetCard.2 ⟨subset_univ _, ?_⟩, hA0⟩
    rw [← card_image_of_injective A0 rem.injective, hA0, hcard]
  refine Finset.sum_nbij'
    (fun p => (univ.filter (fun i => rem i ∈ p.1), univ.filter (fun i => rem i ∈ p.2)))
    (fun p => (p.1.image rem, p.2.image rem))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases mem_product.1 hp with ⟨h1, h2⟩
    rcases hbij1 p.1 h1 with ⟨A0, hA0, hA0eq⟩
    rcases hbij1 p.2 h2 with ⟨B0, hB0, hB0eq⟩
    have h1eq : univ.filter (fun i => rem i ∈ p.1) = A0 := by
      ext i; simp only [mem_filter, mem_univ, true_and, ← hA0eq, mem_image]
      exact ⟨fun ⟨j, hj, hji⟩ => rem.injective hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    have h2eq : univ.filter (fun i => rem i ∈ p.2) = B0 := by
      ext i; simp only [mem_filter, mem_univ, true_and, ← hB0eq, mem_image]
      exact ⟨fun ⟨j, hj, hji⟩ => rem.injective hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    exact mem_product.2 ⟨h1eq ▸ hA0, h2eq ▸ hB0⟩
  · intro p hp
    rcases mem_product.1 hp with ⟨h1, h2⟩
    refine mem_product.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, mem_powersetCard.2 ⟨?_, ?_⟩⟩
    · intro y hy; rw [← himg]; rcases mem_image.1 hy with ⟨i, _, rfl⟩; exact mem_image_of_mem rem (mem_univ i)
    · rw [card_image_of_injective _ rem.injective, (mem_powersetCard.1 h1).2]
    · intro y hy; rw [← himg]; rcases mem_image.1 hy with ⟨i, _, rfl⟩; exact mem_image_of_mem rem (mem_univ i)
    · rw [card_image_of_injective _ rem.injective, (mem_powersetCard.1 h2).2]
  · intro p hp
    rcases mem_product.1 hp with ⟨h1, h2⟩
    have hsub1 := (mem_powersetCard.1 h1).1; have hsub2 := (mem_powersetCard.1 h2).1
    refine Prod.ext ?_ ?_
    · ext y; simp only [mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hy => by rcases mem_image.1 (himg.symm ▸ hsub1 hy) with ⟨i, _, rfl⟩; exact ⟨i, hy, rfl⟩⟩
    · ext y; simp only [mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hy => by rcases mem_image.1 (himg.symm ▸ hsub2 hy) with ⟨i, _, rfl⟩; exact ⟨i, hy, rfl⟩⟩
  · intro p _
    refine Prod.ext ?_ ?_
    · ext i; simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun ⟨j, hj, hji⟩ => rem.injective hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    · ext i; simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun ⟨j, hj, hji⟩ => rem.injective hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  · intro p hp
    rcases mem_product.1 hp with ⟨h1, h2⟩
    have hsub1 := (mem_powersetCard.1 h1).1; have hsub2 := (mem_powersetCard.1 h2).1
    have e1 : (univ.filter fun i => rem i ∈ p.1).image rem = p.1 := by
      ext y; simp only [mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hy => by rcases mem_image.1 (himg.symm ▸ hsub1 hy) with ⟨i, _, rfl⟩; exact ⟨i, hy, rfl⟩⟩
    have e2 : (univ.filter fun i => rem i ∈ p.2).image rem = p.2 := by
      ext y; simp only [mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hy => by rcases mem_image.1 (himg.symm ▸ hsub2 hy) with ⟨i, _, rfl⟩; exact ⟨i, hy, rfl⟩⟩
    rw [e1, e2]


private noncomputable def vecZ (v i : ℕ) : ℤ := (fld v i : ℤ) - 524288

private noncomputable def uZ {N s : ℕ} (v d tw t1 : ℕ) (H : SimpleGraph (Fin N)) (r : Fin s ↪ Fin N)
    (A : Finset (Fin N)) : ℤ := vecZ v (natIdx d tw t1 H r A)

lemma mOf_congr {s : ℕ} {bf bf' : ℕ → ℕ} (h : ∀ i, i < s → bf i = bf' i) : mOf s bf = mOf s bf' := by
  unfold mOf
  congr 1
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)]

lemma lk_lt (tw t1 c : ℕ) (htw : tw ≤ 10) : lk tw t1 c < 1024 := by
  unfold lk
  change (t1 >>> (tw * c)) &&& (1 <<< tw - 1) < 1024
  have h1 := @Nat.and_le_right (t1 >>> (tw * c)) (1 <<< tw - 1)
  have h2 : 1 <<< tw ≤ 1024 := by
    rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.pow_le_pow_right (by norm_num) htw).trans (by norm_num)
  have h3 : 0 < 1 <<< tw := by rw [Nat.shiftLeft_eq, one_mul]; positivity
  omega

lemma getD_mem {A : List ℕ} {j : ℕ} (hj : j < A.length) : A.getD j 0 ∈ A := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

lemma getD_inj {A : List ℕ} (hn : A.Nodup) {i j : ℕ} (hi : i < A.length) (hj : j < A.length)
    (h : A.getD i 0 = A.getD j 0) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (List.Nodup.getElem_inj_iff hn).1 h

private noncomputable def qOf {m d : ℕ} (o : Fin m ↪ Fin 9) (A : List ℕ) (hA : A.length = d ∧ A.Nodup ∧ ∀ x ∈ A, x < m) :
    Fin d ↪ Fin 9 :=
  ⟨fun j => o ⟨A.getD j.val 0, hA.2.2 _ (getD_mem (by rw [hA.1]; exact j.isLt))⟩, fun i j hij => by
    have h1 := o.injective hij
    have h2 : A.getD i.val 0 = A.getD j.val 0 := congrArg Fin.val h1
    exact Fin.ext (getD_inj hA.2.1 (by rw [hA.1]; exact i.isLt) (by rw [hA.1]; exact j.isLt) h2)⟩

lemma qOf_image {m d : ℕ} (o : Fin m ↪ Fin 9) (A : List ℕ) (hA : A.length = d ∧ A.Nodup ∧ ∀ x ∈ A, x < m) :
    univ.image (qOf o A hA) = (fsOf m A).image o := by
  ext y
  simp only [mem_image, mem_univ, true_and, fsOf, mem_filter]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨A.getD j.val 0, hA.2.2 _ (getD_mem (by rw [hA.1]; exact j.isLt))⟩,
      getD_mem (by rw [hA.1]; exact j.isLt), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨k, hk, hk2⟩ := List.mem_iff_getElem.1 hi
    refine ⟨⟨k, by rw [← hA.1]; exact hk⟩, ?_⟩
    show o ⟨A.getD k 0, _⟩ = o i
    congr 1
    exact Fin.ext (by show A.getD k 0 = i.val; rw [List.getD_eq_getElem _ _ hk]; exact hk2)

lemma image_perm_trans {s : ℕ} (τ : Equiv.Perm (Fin s)) (e : Fin s ↪ Fin 9) :
    univ.image (τ.toEmbedding.trans e) = univ.image e := by
  ext y
  simp only [mem_image, mem_univ, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨τ i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨τ.symm i, by simp⟩

lemma codeN_place {s d m g pc a : ℕ} (hs : s ≤ 9) (hsm : s + m = 9) (hsym : isSymLoopless 9 g = true)
    (hp : permOK pc = true) (ha : isPermPack s a = true) (A : List ℕ)
    (hA : A.length = d ∧ A.Nodup ∧ ∀ x ∈ A, x < m) :
    codeN (graphOfNat 9 g) ((permOfCode (s := s) a).toEmbedding.trans (rootE pc hp s hs))
        (qOf (outE pc hp s m hsm) A hA) =
      codeB s d (fun q => mOf s (bSpec s g pc a q)) (eSpec s g pc) A := by
  unfold codeN codeB
  refine enc_congr (fun j hj => ?_) (fun i j hij hj => ?_)
  · rw [dif_pos hj]
    refine mOf_congr fun i hi => ?_
    unfold bN bSpec
    rw [dif_pos hi, rootE_perm hs hp ha]
    have hAj := hA.2.2 _ (getD_mem (j := j) (by rw [hA.1]; exact hj))
    have hdl := dec3_lt ha hi
    show _ = bitg g (nib pc (s + A.getD j 0)) (nib pc (dec3 a i))
    rw [bitg_pvF hsym hp (by omega) (by omega)]
    rfl
  · have hi : i < d := by omega
    rw [dif_pos ⟨hi, hj⟩]
    have hAi := hA.2.2 _ (getD_mem (j := i) (by rw [hA.1]; exact hi))
    have hAj := hA.2.2 _ (getD_mem (j := j) (by rw [hA.1]; exact hj))
    unfold eSpec
    show _ = bitg g (nib pc (s + A.getD i 0)) (nib pc (s + A.getD j 0))
    rw [bitg_pvF hsym hp (by omega) (by omega)]
    rfl

lemma fi_flags {s d tw g t1 pc a : ℕ} (htw : tw ≤ 10) (As : List (List ℕ)) (a' : ℕ) (h : a' < As.length) :
    fi (flagsSpec s d tw As g t1 pc a) a' =
      lk tw t1 (codeB s d (fun q => mOf s (bSpec s g pc a q)) (eSpec s g pc) (As.getD a' [])) := by
  unfold flagsSpec flagsB
  rw [fi_packL _ (by
    intro x hx
    obtain ⟨A, _, rfl⟩ := List.mem_map.1 hx
    exact lk_lt _ _ _ htw) a' (by simpa using h)]
  simp [List.getD_eq_getElem?_getD, h]

lemma list_sum_sub_const (l : List ℕ) (f : ℕ → ℕ) (c : ℕ) :
    (l.map fun a => (f a : ℤ) - c).sum = ((sumL (l.map f) : ℕ) : ℤ) - ((l.length * c : ℕ) : ℤ) := by
  induction l with
  | nil => simp [sumL]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, sumL, List.length_cons]
    change _ = (((f x + sumL (xs.map f) : ℕ)) : ℤ) - _
    push_cast; ring

lemma planS_val (f : ℕ → ℕ) (m K off : ℕ) (bet : ℕ → ℕ) (As Js : List (List ℕ)) :
    (planS f (planOf m K off bet As Js) : ℤ) =
      (K : ℤ) * (Js.map fun J => (bet (fsOf m J).card : ℤ) *
        (((sumL ((idxOf m As J).map f) : ℕ) : ℤ) - (((idxOf m As J).length * off : ℕ) : ℤ)) ^ 2).sum := by
  rw [planS_planOf, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun J _ => ?_
  push_cast; ring

theorem sos_step {s d m g pc a tw t1 : ℕ} (hd : d ∈ [1, 2, 3, 4]) (hs : s ≤ 9) (hsm : s + m = 9)
    (hsym : isSymLoopless 9 g = true) (hp : permOK pc = true) (ha : isPermPack s a = true) (htw : tw ≤ 10)
    (hinv : t1Inv s d tw t1 = true) (As JsP JsN : List (List ℕ)) (hAs : AsOK m d As) (hAsV : AsV m d As)
    (hJs : JsOK m d JsP JsN) (K v acc : ℕ) :
    (acc : ℤ) + (K : ℤ) *
      (∑ p ∈ ((univ.image ((permOfCode (s := s) a).toEmbedding.trans (rootE pc hp s hs)))ᶜ).powersetCard d ×ˢ
          ((univ.image ((permOfCode (s := s) a).toEmbedding.trans (rootE pc hp s hs)))ᶜ).powersetCard d,
        wCoeff d (p.1 ∩ p.2).card *
          (uZ v d tw t1 (graphOfNat 9 g) ((permOfCode (s := s) a).toEmbedding.trans (rootE pc hp s hs)) p.1 *
           uZ v d tw t1 (graphOfNat 9 g) ((permOfCode (s := s) a).toEmbedding.trans (rootE pc hp s hs)) p.2))
      ≤ (stepSpec (planOf m K 524288 (betaAbs d) As JsP) (planOf m K 524288 (betaAbs d) As JsN) v
          (flagsSpec s d tw As g t1 pc a) acc : ℤ) := by
  set r := (permOfCode (s := s) a).toEmbedding.trans (rootE pc hp s hs) with hr
  set o := outE pc hp s m hsm with ho
  have hd4 : d ≤ 4 := by fin_cases hd <;> norm_num
  have himg : univ.image o = (univ.image r)ᶜ := by
    rw [hr, image_perm_trans, ho, outE_image]
  rw [sum_powersetCard_image o (univ.image r) himg
    (fun A B => wCoeff d (A ∩ B).card * (uZ v d tw t1 (graphOfNat 9 g) r A * uZ v d tw t1 (graphOfNat 9 g) r B))]
  have hcard : ∀ p : Finset (Fin m) × Finset (Fin m),
      (p.1.image o ∩ p.2.image o).card = (p.1 ∩ p.2).card := fun p => by
    rw [← Finset.image_inter _ _ o.injective, Finset.card_image_of_injective _ o.injective]
  have hz := zeta_plan hd As JsP JsN hAs hJs (fun S => uZ v d tw t1 (graphOfNat 9 g) r (S.image o))
  have hsum : (∑ p ∈ (univ : Finset (Fin m)).powersetCard d ×ˢ (univ : Finset (Fin m)).powersetCard d,
        wCoeff d (p.1.image o ∩ p.2.image o).card *
          (uZ v d tw t1 (graphOfNat 9 g) r (p.1.image o) * uZ v d tw t1 (graphOfNat 9 g) r (p.2.image o))) =
      ∑ p ∈ (univ : Finset (Fin m)).powersetCard d ×ˢ (univ : Finset (Fin m)).powersetCard d,
        wCoeff d (p.1 ∩ p.2).card *
          (uZ v d tw t1 (graphOfNat 9 g) r (p.1.image o) * uZ v d tw t1 (graphOfNat 9 g) r (p.2.image o)) :=
    Finset.sum_congr rfl fun p _ => by rw [hcard]
  rw [hsum, hz]
  set f : ℕ → ℕ := fun a' => fld v (fi (flagsSpec s d tw As g t1 pc a) a') with hf
  have hx : ∀ a', a' < As.length →
      uZ v d tw t1 (graphOfNat 9 g) r ((fsOf m (As.getD a' [])).image o) = (f a' : ℤ) - (524288 : ℕ) := by
    intro a' ha'
    have hmem : As.getD a' [] ∈ As := by
      rw [List.getD_eq_getElem _ _ ha']; exact List.getElem_mem ha'
    have hA := hAsV _ hmem
    unfold uZ vecZ
    rw [← qOf_image o _ hA, natIdx_eq hd4 hinv, hr, ho, codeN_place hs hsm hsym hp ha _ hA,
      ← fi_flags (s := s) (d := d) (g := g) (t1 := t1) (pc := pc) (a := a) htw As a' ha']
    rfl
  have hin : ∀ J : List ℕ, ((idxOf m As J).map fun a' =>
        uZ v d tw t1 (graphOfNat 9 g) r ((fsOf m (As.getD a' [])).image o)).sum =
      ((sumL ((idxOf m As J).map f) : ℕ) : ℤ) - (((idxOf m As J).length * 524288 : ℕ) : ℤ) := by
    intro J
    rw [← list_sum_sub_const]
    refine congrArg List.sum (List.map_congr_left fun a' ha' => ?_)
    have : a' < As.length := by
      unfold idxOf at ha'
      exact List.mem_range.1 (List.mem_filter.1 ha').1
    exact hx a' this
  simp only [hin]
  unfold stepSpec
  have h1 := nat_sub_cast_ge (Nat.add acc (planS f (planOf m K 524288 (betaAbs d) As JsP)))
    (planS f (planOf m K 524288 (betaAbs d) As JsN))
  have h2 : ((Nat.add acc (planS f (planOf m K 524288 (betaAbs d) As JsP)) : ℕ) : ℤ) =
      (acc : ℤ) + (planS f (planOf m K 524288 (betaAbs d) As JsP) : ℤ) := by
    change ((acc + _ : ℕ) : ℤ) = _; push_cast; ring
  rw [h2, planS_val, planS_val] at h1
  linarith
end

section
open Finset SimpleGraph
open scoped Classical

/-! cut rows and edge rows (7 roots, 2 outside vertices) -/

private noncomputable def rrN (sig pp : ℕ) : ℕ :=
  sumL ((List.range 7).map fun i => sumL ((List.range 7).map fun j =>
    Nat.mul (bitg sig i j) (wPN (nib pp i) (nib pp j))))

private noncomputable def cutOK (sig : ℕ) (c : Cut2) : Bool :=
  allB ((List.range 7).map fun i => Nat.ble (nib (Cut2.pp c) i) 8) &&
  (allB ((List.range 128).map fun k => Nat.ble (nib (Cut2.po c) k) 8) &&
   Nat.beq (Nat.add (Cut2.rpos c) 6656) (Nat.add (Cut2.rneg c) (Nat.mul 2 (rrN sig (Cut2.pp c)))))

private noncomputable def rrC (sig : ℕ) : ℕ := sumL ((List.range 7).map fun i => sumL ((List.range 7).map fun j => bitg sig i j))

private noncomputable def Pz (c : Cut2) (i : Fin 7) : ℤ := (nib (Cut2.pp c) i.val : ℤ)

private noncomputable def maskIdx (mm : Fin 7 → Bool) : ℕ := mOf 7 (fun i => if h : i < 7 then (if mm ⟨i, h⟩ then 1 else 0) else 0)

private noncomputable def Poz (c : Cut2) (mm : Fin 7 → Bool) : ℤ := (nib (Cut2.po c) (maskIdx mm) : ℤ)

private noncomputable def cutT (B : ℕ) (G : SimpleGraph (Fin 9)) (R : SimpleGraph (Fin 7)) (P : Fin 7 → ℤ)
    (P_out : (Fin 7 → Bool) → ℤ) (r : Fin 7 ↪ Fin 9) (x y : Fin 9) : ℤ :=
  (if G.Adj x y then 306 * wPair (P_out (fun i => decide (G.Adj x (r i))))
      (P_out (fun i => decide (G.Adj y (r i)))) else 0) +
   (∑ i : Fin 7, if G.Adj (r i) x then
      36 * wPair (P i) (P_out (fun j => decide (G.Adj x (r j)))) else 0) +
   (∑ i : Fin 7, ∑ j : Fin 7, if R.Adj i j then wPair (P i) (P j) else 0) - 64 * (B : ℤ)

private noncomputable def edgeT (G : SimpleGraph (Fin 9)) (R : SimpleGraph (Fin 7)) (a b : ℤ) (r : Fin 7 ↪ Fin 9)
    (x y : Fin 9) : ℤ :=
  a * ((if G.Adj x y then (306 : ℤ) else 0) +
        (∑ i : Fin 7, if G.Adj (r i) x then (36 : ℤ) else 0) +
        (∑ i : Fin 7, ∑ j : Fin 7, if R.Adj i j then (1 : ℤ) else 0)) + b

lemma wPN_cast {a b : ℕ} (ha : a ≤ 8) (hb : b ≤ 8) : ((wPN a b : ℕ) : ℤ) = wPair a b := by
  unfold wPN wPair
  change (((a * b + (8 - a) * (8 - b) : ℕ)) : ℤ) = _
  push_cast [Nat.cast_sub ha, Nat.cast_sub hb]; ring

lemma sumL_range_cast (n : ℕ) (F : ℕ → ℕ) :
    ((sumL ((List.range n).map F) : ℕ) : ℤ) = ∑ i : Fin n, (F i.val : ℤ) := by
  rw [sumL_eq, sum_map_range, Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => (F i : ℤ))]

lemma cutOK_spec {sig : ℕ} {c : Cut2} (h : cutOK sig c = true) :
    (∀ i, i < 7 → nib (Cut2.pp c) i ≤ 8) ∧ (∀ k, k < 128 → nib (Cut2.po c) k ≤ 8) ∧
      (Cut2.rpos c) + 6656 = (Cut2.rneg c) + 2 * rrN sig (Cut2.pp c) := by
  unfold cutOK at h
  simp only [Bool.and_eq_true, allB_eq_true, List.mem_map, List.mem_range, forall_exists_index, and_imp] at h
  refine ⟨fun i hi => ?_, fun k hk => ?_, ?_⟩
  · exact Nat.le_of_ble_eq_true (h.1 _ i hi rfl)
  · exact Nat.le_of_ble_eq_true (h.2.1 _ k hk rfl)
  · exact Nat.eq_of_beq_eq_true h.2.2

lemma maskIdx_lt (mm : Fin 7 → Bool) : maskIdx mm < 128 := by
  have := mOf_lt 7 (fun i => if h : i < 7 then (if mm ⟨i, h⟩ then 1 else 0) else 0)
    (fun i => by split_ifs <;> omega)
  simpa [maskIdx] using this

lemma Pz_bound {sig : ℕ} {c : Cut2} (h : cutOK sig c = true) (i : Fin 7) : 0 ≤ Pz c i ∧ Pz c i ≤ 8 := by
  have := (cutOK_spec h).1 i.val i.isLt
  unfold Pz; constructor <;> omega

lemma Poz_bound {sig : ℕ} {c : Cut2} (h : cutOK sig c = true) (mm : Fin 7 → Bool) :
    0 ≤ Poz c mm ∧ Poz c mm ≤ 8 := by
  have := (cutOK_spec h).2.1 _ (maskIdx_lt mm)
  unfold Poz; constructor <;> omega

lemma rrN_cast {sig : ℕ} (hsig : isSymLoopless 7 sig = true) {c : Cut2} (h : cutOK sig c = true) :
    ((rrN sig (Cut2.pp c) : ℕ) : ℤ) =
      ∑ i : Fin 7, ∑ j : Fin 7, if (graphOfNat 7 sig).Adj i j then wPair (Pz c i) (Pz c j) else 0 := by
  unfold rrN
  rw [sumL_range_cast]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumL_range_cast]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := (cutOK_spec h).1 i.val i.isLt
  have hj := (cutOK_spec h).1 j.val j.isLt
  change (((bitg sig i.val j.val * wPN (nib (Cut2.pp c) i.val) (nib (Cut2.pp c) j.val) : ℕ)) : ℤ) = _
  rw [graphOfNat_adj_iff hsig, bitg_eq_ite]
  push_cast [wPN_cast hi hj]
  unfold Pz
  split_ifs <;> simp

lemma rrC_cast {sig : ℕ} (hsig : isSymLoopless 7 sig = true) :
    ((rrC sig : ℕ) : ℤ) = ∑ i : Fin 7, ∑ j : Fin 7, if (graphOfNat 7 sig).Adj i j then (1 : ℤ) else 0 := by
  unfold rrC
  rw [sumL_range_cast]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumL_range_cast]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [graphOfNat_adj_iff hsig, bitg_eq_ite]
  split_ifs <;> simp

lemma sum_pair_erase (o : Fin 2 ↪ Fin 9) (S : Finset (Fin 9)) (himg : univ.image o = S) (F : Fin 9 → Fin 9 → ℤ) :
    (∑ x ∈ S, ∑ y ∈ S.erase x, F x y) = F (o 0) (o 1) + F (o 1) (o 0) := by
  have hne : o 0 ≠ o 1 := fun h => by simpa using o.injective h
  have hS : S = {o 0, o 1} := by
    rw [← himg]; ext z
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  have e0 : ({o 0, o 1} : Finset (Fin 9)).erase (o 0) = {o 1} := by
    ext z; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h2 h1
      · exact h2
    · rintro rfl; exact ⟨hne.symm, Or.inr rfl⟩
  have e1 : ({o 0, o 1} : Finset (Fin 9)).erase (o 1) = {o 0} := by
    ext z; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact h2
      · exact absurd h2 h1
    · rintro rfl; exact ⟨hne, Or.inl rfl⟩
  rw [hS, Finset.sum_pair hne, e0, e1, Finset.sum_singleton, Finset.sum_singleton]

lemma e7_eq {g pc : ℕ} (hsym : isSymLoopless 9 g = true) (hp : permOK pc = true) :
    eSpec 7 g pc 0 1 = if (graphOfNat 9 g).Adj (pvF pc 7) (pvF pc 8) then 1 else 0 := by
  unfold eSpec
  show bitg g (nib pc 7) (nib pc 8) = _
  rw [bitg_pvF hsym hp (by omega) (by omega)]

lemma wPair_comm (a b : ℤ) : wPair a b = wPair b a := by unfold wPair; ring

section place7
variable {g pc a : ℕ} (hsym : isSymLoopless 9 g = true) (hp : permOK pc = true) (ha : isPermPack 7 a = true)
include hsym hp ha

lemma b7_eq (q : ℕ) (hq : q < 2) (i : ℕ) (hi : i < 7) :
    bSpec 7 g pc a q i = if (graphOfNat 9 g).Adj (pvF pc (7 + q))
      (((permOfCode (s := 7) a).toEmbedding.trans (rootE pc hp 7 (by norm_num))) ⟨i, hi⟩) then 1 else 0 := by
  unfold bSpec
  rw [rootE_perm (by norm_num) hp ha]
  have hdl := dec3_lt ha hi
  show bitg g (nib pc (7 + q)) (nib pc (dec3 a i)) = _
  rw [bitg_pvF hsym hp (by omega) (by omega)]

lemma maskIdx7 (q : ℕ) (hq : q < 2) :
    maskIdx (fun i => decide ((graphOfNat 9 g).Adj (pvF pc (7 + q))
      (((permOfCode (s := 7) a).toEmbedding.trans (rootE pc hp 7 (by norm_num))) i))) =
      mOf 7 (bSpec 7 g pc a q) := by
  unfold maskIdx
  refine mOf_congr fun i hi => ?_
  rw [dif_pos hi, b7_eq hsym hp ha q hq i hi]
  simp

end place7

theorem cut_step {g pc a sig : ℕ} (hsym : isSymLoopless 9 g = true) (hp : permOK pc = true)
    (ha : isPermPack 7 a = true) (hsig : isSymLoopless 7 sig = true) (c : Cut2) (hc : cutOK sig c = true)
    (acc : ℕ) :
    (acc : ℤ) + ((Cut2.mu c) : ℤ) *
      (∑ x ∈ (univ.image ((permOfCode (s := 7) a).toEmbedding.trans (rootE pc hp 7 (by norm_num))))ᶜ,
        ∑ y ∈ ((univ.image ((permOfCode (s := 7) a).toEmbedding.trans (rootE pc hp 7 (by norm_num))))ᶜ).erase x,
          cutT 52 (graphOfNat 9 g) (graphOfNat 7 sig) (Pz c) (Poz c)
            ((permOfCode (s := 7) a).toEmbedding.trans (rootE pc hp 7 (by norm_num))) x y)
      ≤ (cutSpec (Cut2.pp c) (Cut2.po c) (Cut2.mu c) (Cut2.rpos c) (Cut2.rneg c) (eSpec 7 g pc 0 1) (bSpec 7 g pc a 0) (bSpec 7 g pc a 1) acc : ℤ) := by
  set r := (permOfCode (s := 7) a).toEmbedding.trans (rootE pc hp 7 (by norm_num)) with hr
  set o := outE pc hp 7 2 (by norm_num) with ho
  have himg : univ.image o = (univ.image r)ᶜ := by rw [hr, image_perm_trans, ho, outE_image]
  rw [sum_pair_erase o _ himg]
  have ho0 : o 0 = pvF pc (7 + 0) := rfl
  have ho1 : o 1 = pvF pc (7 + 1) := rfl
  obtain ⟨hPP, hPO, hrr⟩ := cutOK_spec hc
  have hm0 := maskIdx7 hsym hp ha 0 (by norm_num)
  have hm1 := maskIdx7 hsym hp ha 1 (by norm_num)
  have hl0 := maskIdx_lt (fun i => decide ((graphOfNat 9 g).Adj (pvF pc (7 + 0)) (r i)))
  have hl1 := maskIdx_lt (fun i => decide ((graphOfNat 9 g).Adj (pvF pc (7 + 1)) (r i)))
  rw [← hr] at hm0 hm1
  rw [hm0] at hl0; rw [hm1] at hl1
  set px := nib (Cut2.po c) (mOf 7 (bSpec 7 g pc a 0)) with hpx
  set py := nib (Cut2.po c) (mOf 7 (bSpec 7 g pc a 1)) with hpy
  have hpx8 : px ≤ 8 := hPO _ hl0
  have hpy8 : py ≤ 8 := hPO _ hl1
  have hPo0 : Poz c (fun i => decide ((graphOfNat 9 g).Adj (pvF pc (7 + 0)) (r i))) = (px : ℤ) := by
    unfold Poz; rw [hm0]
  have hPo1 : Poz c (fun i => decide ((graphOfNat 9 g).Adj (pvF pc (7 + 1)) (r i))) = (py : ℤ) := by
    unfold Poz; rw [hm1]
  have hb0 : ∀ i : Fin 7, ((bSpec 7 g pc a 0 i.val : ℕ) : ℤ) =
      if (graphOfNat 9 g).Adj (r i) (pvF pc (7 + 0)) then 1 else 0 := fun i => by
    rw [b7_eq hsym hp ha 0 (by norm_num) i.val i.isLt, SimpleGraph.adj_comm]; split_ifs <;> simp
  have hb1 : ∀ i : Fin 7, ((bSpec 7 g pc a 1 i.val : ℕ) : ℤ) =
      if (graphOfNat 9 g).Adj (r i) (pvF pc (7 + 1)) then 1 else 0 := fun i => by
    rw [b7_eq hsym hp ha 1 (by norm_num) i.val i.isLt, SimpleGraph.adj_comm]; split_ifs <;> simp
  have he : ((eSpec 7 g pc 0 1 : ℕ) : ℤ) = if (graphOfNat 9 g).Adj (pvF pc (7 + 0)) (pvF pc (7 + 1)) then 1 else 0 := by
    rw [e7_eq hsym hp]; split_ifs <;> simp
  have hRR := rrN_cast hsig hc
  -- the evaluator side
  have hS0 : ((sumL ((List.range 7).map fun i => Nat.mul (bSpec 7 g pc a 0 i) (wPN (nib (Cut2.pp c) i) px)) : ℕ) : ℤ) =
      ∑ i : Fin 7, if (graphOfNat 9 g).Adj (r i) (pvF pc (7 + 0)) then 36 * wPair (Pz c i) px / 36 else 0 := by
    rw [sumL_range_cast]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (((bSpec 7 g pc a 0 i.val * wPN (nib (Cut2.pp c) i.val) px : ℕ)) : ℤ) = _
    push_cast [wPN_cast (hPP i.val i.isLt) hpx8, hb0 i]
    unfold Pz
    split_ifs <;> simp
  have hS1 : ((sumL ((List.range 7).map fun i => Nat.mul (bSpec 7 g pc a 1 i) (wPN (nib (Cut2.pp c) i) py)) : ℕ) : ℤ) =
      ∑ i : Fin 7, if (graphOfNat 9 g).Adj (r i) (pvF pc (7 + 1)) then 36 * wPair (Pz c i) py / 36 else 0 := by
    rw [sumL_range_cast]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (((bSpec 7 g pc a 1 i.val * wPN (nib (Cut2.pp c) i.val) py : ℕ)) : ℤ) = _
    push_cast [wPN_cast (hPP i.val i.isLt) hpy8, hb1 i]
    unfold Pz
    split_ifs <;> simp
  have hT0 : (∑ i : Fin 7, if (graphOfNat 9 g).Adj (r i) (pvF pc (7 + 0)) then 36 * wPair (Pz c i) (px : ℤ) else 0) =
      36 * ∑ i : Fin 7, if (graphOfNat 9 g).Adj (r i) (pvF pc (7 + 0)) then 36 * wPair (Pz c i) px / 36 else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hT1 : (∑ i : Fin 7, if (graphOfNat 9 g).Adj (r i) (pvF pc (7 + 1)) then 36 * wPair (Pz c i) (py : ℤ) else 0) =
      36 * ∑ i : Fin 7, if (graphOfNat 9 g).Adj (r i) (pvF pc (7 + 1)) then 36 * wPair (Pz c i) py / 36 else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  unfold cutT
  rw [ho0, ho1, hPo0, hPo1, hT0, hT1, ← hS0, ← hS1, ← hRR]
  have hE0 : (if (graphOfNat 9 g).Adj (pvF pc (7 + 0)) (pvF pc (7 + 1)) then 306 * wPair (px : ℤ) py else 0) =
      306 * ((eSpec 7 g pc 0 1 : ℕ) : ℤ) * ((wPN px py : ℕ) : ℤ) := by
    rw [he, wPN_cast hpx8 hpy8]; split_ifs <;> simp
  have hE1 : (if (graphOfNat 9 g).Adj (pvF pc (7 + 1)) (pvF pc (7 + 0)) then 306 * wPair (py : ℤ) px else 0) =
      306 * ((eSpec 7 g pc 0 1 : ℕ) : ℤ) * ((wPN px py : ℕ) : ℤ) := by
    rw [he, wPN_cast hpx8 hpy8, SimpleGraph.adj_comm, wPair_comm]; split_ifs <;> simp
  rw [hE0, hE1]
  unfold cutSpec
  have h1 := nat_sub_cast_ge (Nat.add acc (Nat.mul (Cut2.mu c) (Nat.add (Cut2.rpos c) (Nat.add
      (Nat.mul 612 (Nat.mul (eSpec 7 g pc 0 1) (wPN px py)))
      (Nat.mul 36 (Nat.add (sumL ((List.range 7).map fun i => Nat.mul (bSpec 7 g pc a 0 i) (wPN (nib (Cut2.pp c) i) px)))
        (sumL ((List.range 7).map fun i => Nat.mul (bSpec 7 g pc a 1 i) (wPN (nib (Cut2.pp c) i) py)))))))))
    (Nat.mul (Cut2.mu c) (Cut2.rneg c))
  refine le_trans (le_of_eq ?_) h1
  simp only [Nat.add_eq, Nat.mul_eq]
  have hrr' : ((Cut2.rpos c) : ℤ) + 6656 = (Cut2.rneg c) + 2 * (rrN sig (Cut2.pp c) : ℤ) := by exact_mod_cast hrr
  push_cast
  linear_combination (-((Cut2.mu c) : ℤ)) * hrr'

theorem edge_step {g pc a sig : ℕ} (hsym : isSymLoopless 9 g = true) (hp : permOK pc = true)
    (ha : isPermPack 7 a = true) (hsig : isSymLoopless 7 sig = true) (eap ean ebp ebn rr2 : ℕ)
    (hrr : rr2 = 2 * rrC sig) (acc : ℕ) :
    (acc : ℤ) +
      (∑ x ∈ (univ.image ((permOfCode (s := 7) a).toEmbedding.trans (rootE pc hp 7 (by norm_num))))ᶜ,
        ∑ y ∈ ((univ.image ((permOfCode (s := 7) a).toEmbedding.trans (rootE pc hp 7 (by norm_num))))ᶜ).erase x,
          edgeT (graphOfNat 9 g) (graphOfNat 7 sig) ((eap : ℤ) - ean) ((ebp : ℤ) - ebn)
            ((permOfCode (s := 7) a).toEmbedding.trans (rootE pc hp 7 (by norm_num))) x y)
      ≤ (edgeStep eap ean ebp ebn (edgeU (eSpec 7 g pc 0 1) rr2 (bSpec 7 g pc a 0) (bSpec 7 g pc a 1)) acc : ℤ) := by
  set r := (permOfCode (s := 7) a).toEmbedding.trans (rootE pc hp 7 (by norm_num)) with hr
  set o := outE pc hp 7 2 (by norm_num) with ho
  have himg : univ.image o = (univ.image r)ᶜ := by rw [hr, image_perm_trans, ho, outE_image]
  rw [sum_pair_erase o _ himg]
  have ho0 : o 0 = pvF pc (7 + 0) := rfl
  have ho1 : o 1 = pvF pc (7 + 1) := rfl
  have hb0 : ∀ i : Fin 7, ((bSpec 7 g pc a 0 i.val : ℕ) : ℤ) =
      if (graphOfNat 9 g).Adj (r i) (pvF pc (7 + 0)) then 1 else 0 := fun i => by
    rw [b7_eq hsym hp ha 0 (by norm_num) i.val i.isLt, SimpleGraph.adj_comm]; split_ifs <;> simp
  have hb1 : ∀ i : Fin 7, ((bSpec 7 g pc a 1 i.val : ℕ) : ℤ) =
      if (graphOfNat 9 g).Adj (r i) (pvF pc (7 + 1)) then 1 else 0 := fun i => by
    rw [b7_eq hsym hp ha 1 (by norm_num) i.val i.isLt, SimpleGraph.adj_comm]; split_ifs <;> simp
  have he : ((eSpec 7 g pc 0 1 : ℕ) : ℤ) = if (graphOfNat 9 g).Adj (pvF pc (7 + 0)) (pvF pc (7 + 1)) then 1 else 0 := by
    rw [e7_eq hsym hp]; split_ifs <;> simp
  have hS0 : ((sumL ((List.range 7).map (bSpec 7 g pc a 0)) : ℕ) : ℤ) * 36 =
      ∑ i : Fin 7, if (graphOfNat 9 g).Adj (r i) (pvF pc (7 + 0)) then (36 : ℤ) else 0 := by
    rw [sumL_range_cast, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb0 i]; split_ifs <;> simp
  have hS1 : ((sumL ((List.range 7).map (bSpec 7 g pc a 1)) : ℕ) : ℤ) * 36 =
      ∑ i : Fin 7, if (graphOfNat 9 g).Adj (r i) (pvF pc (7 + 1)) then (36 : ℤ) else 0 := by
    rw [sumL_range_cast, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb1 i]; split_ifs <;> simp
  have hE0 : (if (graphOfNat 9 g).Adj (pvF pc (7 + 0)) (pvF pc (7 + 1)) then (306 : ℤ) else 0) =
      306 * ((eSpec 7 g pc 0 1 : ℕ) : ℤ) := by rw [he]; split_ifs <;> simp
  have hE1 : (if (graphOfNat 9 g).Adj (pvF pc (7 + 1)) (pvF pc (7 + 0)) then (306 : ℤ) else 0) =
      306 * ((eSpec 7 g pc 0 1 : ℕ) : ℤ) := by rw [he, SimpleGraph.adj_comm]; split_ifs <;> simp
  unfold edgeT
  rw [ho0, ho1, hE0, hE1, ← hS0, ← hS1, ← rrC_cast hsig]
  unfold edgeStep edgeU
  have h1 := nat_sub_cast_ge (Nat.add acc (Nat.add (Nat.mul eap (Nat.add (Nat.mul 612 (eSpec 7 g pc 0 1))
      (Nat.add (Nat.mul 36 (Nat.add (sumL ((List.range 7).map (bSpec 7 g pc a 0)))
        (sumL ((List.range 7).map (bSpec 7 g pc a 1))))) rr2))) (Nat.mul 2 ebp)))
    (Nat.add (Nat.mul ean (Nat.add (Nat.mul 612 (eSpec 7 g pc 0 1))
      (Nat.add (Nat.mul 36 (Nat.add (sumL ((List.range 7).map (bSpec 7 g pc a 0)))
        (sumL ((List.range 7).map (bSpec 7 g pc a 1))))) rr2))) (Nat.mul 2 ebn))
  refine le_trans (le_of_eq ?_) h1
  simp only [Nat.add_eq, Nat.mul_eq]
  subst hrr
  push_cast
  ring
end

section
open Finset SimpleGraph
open scoped Classical

/-! per-subset value: all embeddings with a given image, over all types -/

lemma sum_same_image {s : ℕ} (G : SimpleGraph (Fin 9)) (σ : SimpleGraph (Fin s)) (r0 : Fin s ↪ Fin 9)
    (h0 : ∀ i j : Fin s, G.Adj (r0 i) (r0 j) ↔ σ.Adj i j) (f : (Fin s ↪ Fin 9) → ℤ) :
    (∑ r ∈ (univ : Finset (Fin s ↪ Fin 9)).filter
        (fun r : Fin s ↪ Fin 9 => univ.image r = univ.image r0 ∧ ∀ i j : Fin s, G.Adj (r i) (r j) ↔ σ.Adj i j), f r) =
      ∑ τ ∈ (univ : Finset (Equiv.Perm (Fin s))).filter (isAut σ), f (τ.toEmbedding.trans r0) := by
  symm
  refine Finset.sum_nbij (fun τ => τ.toEmbedding.trans r0) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro τ hτ
    have hτ' : isAut σ τ := (mem_filter.1 hτ).2
    refine mem_filter.2 ⟨mem_univ _, image_perm_trans τ r0, fun i j => ?_⟩
    show G.Adj (r0 (τ i)) (r0 (τ j)) ↔ _
    rw [h0]; exact hτ' i j
  · intro τ _ τ' _ h
    refine Equiv.ext fun i => r0.injective ?_
    exact congrFun (congrArg DFunLike.coe h) i
  · intro r hr
    have hr' := (mem_filter.1 hr).2
    obtain ⟨ρ, hρ⟩ := emb_same_image r0 r hr'.1
    refine ⟨ρ, mem_filter.2 ⟨mem_univ _, fun i j => ?_⟩, hρ.symm⟩
    rw [← h0, ← hr'.2 i j, hρ]; rfl

/-- hypotheses on the type table used by the subset loop -/
private structure TyOK (s : ℕ) (ty : ℕ → TD) (nty : ℕ) : Prop where
  sym : ∀ t, t < nty → isSymLoopless s (TD.sig (ty t)) = true
  aut : ∀ t, t < nty → autListOk s (TD.sig (ty t)) (TD.auts (ty t)) = true
  fp : ∀ t, t < nty → ∀ t', t' < nty → t ≠ t' →
    fpGraph (graphOfNat s (TD.sig (ty t))) ≠ fpGraph (graphOfNat s (TD.sig (ty t')))

private noncomputable def ValS {s : ℕ} (g : ℕ) (ty : ℕ → TD) (nty : ℕ) (W : TD → (Fin s ↪ Fin 9) → ℤ)
    (S : Finset (Fin 9)) : ℤ :=
  ∑ t ∈ Finset.range nty, ∑ r ∈ (univ : Finset (Fin s ↪ Fin 9)).filter
      (fun r : Fin s ↪ Fin 9 => univ.image r = S ∧
        ∀ i j : Fin s, (graphOfNat 9 g).Adj (r i) (r j) ↔ (graphOfNat s (TD.sig (ty t))).Adj i j), W (ty t) r

lemma ValS_eq {s : ℕ} (hs8 : s ≤ 8) (g : ℕ) (ty : ℕ → TD) (nty : ℕ) (hty : TyOK s ty nty)
    (W : TD → (Fin s ↪ Fin 9) → ℤ) (t0 : ℕ) (ht0 : t0 < nty) (r0 : Fin s ↪ Fin 9)
    (h0 : ∀ i j : Fin s, (graphOfNat 9 g).Adj (r0 i) (r0 j) ↔ (graphOfNat s (TD.sig (ty t0))).Adj i j) :
    ValS g ty nty W (univ.image r0) =
      ((TD.auts (ty t0)).map fun c => W (ty t0) ((permOfCode (s := s) c).toEmbedding.trans r0)).sum := by
  unfold ValS
  have hcomap : (graphOfNat 9 g).comap r0 = graphOfNat s (TD.sig (ty t0)) := by
    ext i j; exact h0 i j
  rw [Finset.sum_eq_single t0]
  · rw [sum_same_image _ _ r0 h0, sum_aut_eq_list hs8 (hty.sym t0 ht0) _ (hty.aut t0 ht0)]
  · intro t ht hne
    have hno := fpGraph_ne_no_emb (graphOfNat 9 g) (graphOfNat s (TD.sig (ty t))) (univ.image r0) r0 rfl
      (by rw [hcomap]; exact hty.fp t0 ht0 t (Finset.mem_range.1 ht) (Ne.symm hne))
    refine Finset.sum_eq_zero fun r hr => ?_
    exact absurd ⟨r, (mem_filter.1 hr).2⟩ hno
  · intro h; exact absurd (Finset.mem_range.2 ht0) h

lemma autListOk_perm {s g : ℕ} {L : List ℕ} (h : autListOk s g L = true) : ∀ c ∈ L, isPermPack s c = true := by
  unfold autListOk at h
  simp only [evalNat_eq, Bool.and_eq_true, List.all_eq_true] at h
  exact fun c hc => (h.1.2 c hc).1
end

section
open Finset SimpleGraph
open scoped Classical

private structure PlaceOK (s : ℕ) (hs : s ≤ 9) (g : ℕ) (ty : ℕ → TD) (nty : ℕ) (W : TD → (Fin s ↪ Fin 9) → ℤ)
    (place : ℕ → ℕ → List ℕ → List Cut2 → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  step : ∀ t, t < nty → ∀ (pc : ℕ) (hp : permOK pc = true) (a : ℕ), isPermPack s a = true → ∀ acc : ℕ,
    (acc : ℤ) + W (ty t) ((permOfCode (s := s) a).toEmbedding.trans (rootE pc hp s hs)) ≤
      (place g (TD.t1 (ty t)) (TD.vecs (ty t)) (TD.cuts (ty t)) (TD.eap (ty t)) (TD.ean (ty t)) (TD.ebp (ty t)) (TD.ebn (ty t)) (TD.rr2 (ty t)) pc a acc : ℤ)
  zero : ∀ t, t < nty → noRows (TD.vecs (ty t)) (TD.cuts (ty t)) (TD.eap (ty t)) (TD.ean (ty t)) (TD.ebp (ty t)) (TD.ebn (ty t)) = true →
    ∀ r, W (ty t) r = 0

theorem subLoop_sound {s : ℕ} (hs8 : s ≤ 8) {g : ℕ} (hsym : isSymLoopless 9 g = true) (ty : ℕ → TD) (nty : ℕ)
    (hty : TyOK s ty nty) (W : TD → (Fin s ↪ Fin 9) → ℤ) (chk : ℕ → ℕ → ℕ → Bool) (mask : ℕ → ℕ)
    (place : ℕ → ℕ → List ℕ → List Cut2 → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (hchk : ∀ g sig pc, chk g sig pc = chkSpec s g sig pc) (hmask : ∀ pc, mask pc = maskSpec s pc)
    (hpl : PlaceOK s (by omega) g ty nty W place) (h : ℕ) :
    ∀ (n j lb acc : ℕ) (k : ℕ → ℕ → Bool), subLoop ty nty chk mask place g h n j lb acc k = true →
      ∃ (Ss : List (Finset (Fin 9))) (lb' acc' : ℕ), k lb' acc' = true ∧ Ss.length = n ∧
        (∀ S ∈ Ss, S.card = s ∧ lb ≤ setMask S) ∧ (Ss.map setMask).Pairwise (· < ·) ∧
        (acc : ℤ) + (Ss.map (ValS g ty nty W)).sum ≤ acc' := by
  intro n
  induction n with
  | zero =>
    intro j lb acc k hk
    exact ⟨[], lb, acc, by simpa [subLoop] using hk, rfl, by simp, by simp, by simp⟩
  | succ n ih =>
    intro j lb acc k hk
    simp only [subLoop, evalNat_eq] at hk
    generalize htt : Nat.land (Nat.land (Nat.shiftRight h (Nat.mul 44 j)) 17592186044415) 255 = t at hk
    generalize hpcc : Nat.shiftRight (Nat.land (Nat.shiftRight h (Nat.mul 44 j)) 17592186044415) 8 = pc at hk
    rcases htd : ty t with ⟨sig, auts, t1, vecs, cuts, eap, ean, ebp, ebn, rr2⟩
    rw [htd] at hk
    simp only at hk
    by_cases hcond : Bool.and (Nat.blt t nty) (Bool.and (Nat.ble lb (mask pc)) (chk g sig pc)) = true
    · rw [hcond, cond_true] at hk
      simp only [Bool.and_eq_true] at hcond
      have ht : t < nty := by simpa [Nat.blt_eq] using hcond.1
      have hlb : lb ≤ mask pc := Nat.le_of_ble_eq_true hcond.2.1
      have hsig : isSymLoopless s sig = true := by have := hty.sym t ht; rw [htd] at this; exact this
      have hc := hcond.2.2
      rw [hchk] at hc
      obtain ⟨hp, hind⟩ := chkSpec_spec (by omega : s ≤ 9) hsym hsig hc
      set r0 := rootE pc hp s (by omega) with hr0
      have hmk : mask pc = setMask (univ.image r0) := by rw [hmask, maskSpec_eq pc hp s (by omega)]
      obtain ⟨Ss, lb', acc', hk', hlen, hmem, hpw, hacc⟩ := ih _ _ _ _ hk
      have hind' : ∀ i j : Fin s, (graphOfNat 9 g).Adj (r0 i) (r0 j) ↔ (graphOfNat s (TD.sig (ty t))).Adj i j := by
        rw [htd]; exact hind
      have hval := ValS_eq hs8 g ty nty hty W t ht r0 hind'
      have hperm := autListOk_perm (hty.aut t ht)
      have hstep := hpl.step t ht pc hp
      have hzero := hpl.zero t ht
      rw [htd] at hval hperm hstep hzero
      simp only at hval hperm hstep hzero
      have hACC : (acc : ℤ) + ValS g ty nty W (univ.image r0) ≤
          ((bif noRows vecs cuts eap ean ebp ebn then acc
            else autLoop (place g t1 vecs cuts eap ean ebp ebn rr2 pc) auts acc : ℕ) : ℤ) := by
        rw [hval]
        by_cases hnr : noRows vecs cuts eap ean ebp ebn = true
        · rw [hnr, cond_true]
          have : (auts.map fun c => W (TD.mk sig auts t1 vecs cuts eap ean ebp ebn rr2)
              ((permOfCode (s := s) c).toEmbedding.trans r0)).sum = 0 :=
            List.sum_eq_zero fun x hx => by
              obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
              exact hzero hnr _
          rw [this]; simp
        · rw [Bool.not_eq_true] at hnr
          rw [hnr, cond_false]
          exact autLoop_ge _ _ auts (fun a ha acc => hstep a (hperm a ha) acc) acc
      refine ⟨univ.image r0 :: Ss, lb', acc', hk', by simp [hlen], ?_, ?_, ?_⟩
      · intro S hS
        rcases List.mem_cons.1 hS with rfl | hS
        · refine ⟨?_, by rw [← hmk]; exact hlb⟩
          rw [Finset.card_image_of_injective _ r0.injective]; simp
        · have := hmem S hS
          exact ⟨this.1, by have := this.2; change mask pc + 1 ≤ _ at this; omega⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun x hx => ?_, hpw⟩
        obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hx
        have := (hmem S hS).2
        change mask pc + 1 ≤ _ at this
        rw [← hmk]; omega
      · rw [List.map_cons, List.sum_cons]
        linarith
    · rw [Bool.not_eq_true] at hcond
      rw [hcond, cond_false] at hk
      exact absurd hk Bool.false_ne_true
end

section
open Finset SimpleGraph
open scoped Classical

/-- total of one block: all types, all embeddings inducing the type -/
private noncomputable def Tot {s : ℕ} (g : ℕ) (ty : ℕ → TD) (nty : ℕ) (W : TD → (Fin s ↪ Fin 9) → ℤ) : ℤ :=
  ∑ t ∈ Finset.range nty, ∑ r ∈ (univ : Finset (Fin s ↪ Fin 9)).filter
      (fun r : Fin s ↪ Fin 9 =>
        ∀ i j : Fin s, (graphOfNat 9 g).Adj (r i) (r j) ↔ (graphOfNat s (TD.sig (ty t))).Adj i j), W (ty t) r

lemma Tot_eq_sum_ValS {s : ℕ} (g : ℕ) (ty : ℕ → TD) (nty : ℕ) (W : TD → (Fin s ↪ Fin 9) → ℤ) :
    Tot g ty nty W = ∑ S ∈ (univ : Finset (Fin 9)).powersetCard s, ValS g ty nty W S := by
  unfold Tot ValS
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin s ↪ Fin 9 => univ.image r)
    (t := (univ : Finset (Fin 9)).powersetCard s)]
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r; simp only [mem_filter, mem_univ, true_and]; tauto
  · intro r _
    refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ r.injective]; simp

theorem sub_total {s : ℕ} (hs8 : s ≤ 8) {g : ℕ} (hsym : isSymLoopless 9 g = true) (ty : ℕ → TD) (nty : ℕ)
    (hty : TyOK s ty nty) (W : TD → (Fin s ↪ Fin 9) → ℤ) (chk : ℕ → ℕ → ℕ → Bool) (mask : ℕ → ℕ)
    (place : ℕ → ℕ → List ℕ → List Cut2 → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (hchk : ∀ g sig pc, chk g sig pc = chkSpec s g sig pc) (hmask : ∀ pc, mask pc = maskSpec s pc)
    (hpl : PlaceOK s (by omega) g ty nty W place) (h n j lb acc : ℕ) (k : ℕ → ℕ → Bool)
    (hn : n = Nat.choose 9 s) (hk : subLoop ty nty chk mask place g h n j lb acc k = true) :
    ∃ lb' acc' : ℕ, k lb' acc' = true ∧ (acc : ℤ) + Tot g ty nty W ≤ acc' := by
  obtain ⟨Ss, lb', acc', hk', hlen, hmem, hpw, hacc⟩ :=
    subLoop_sound hs8 hsym ty nty hty W chk mask place hchk hmask hpl h n j lb acc k hk
  refine ⟨lb', acc', hk', ?_⟩
  have hnd : Ss.Nodup := by
    have : (Ss.map setMask).Nodup := hpw.imp (fun h => ne_of_lt h)
    exact List.Nodup.of_map _ this
  have hsub : Ss.toFinset ⊆ (univ : Finset (Fin 9)).powersetCard s := by
    intro S hS
    exact mem_powersetCard.2 ⟨subset_univ _, (hmem S (List.mem_toFinset.1 hS)).1⟩
  have heq : Ss.toFinset = (univ : Finset (Fin 9)).powersetCard s := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_powersetCard, List.toFinset_card_of_nodup hnd, hlen, hn]; simp
  rw [Tot_eq_sum_ValS, ← heq, List.sum_toFinset _ hnd]
  exact hacc
end

section
open Finset SimpleGraph
open scoped Classical

/-! the value of one placement, and the placement functions of the four blocks -/

private noncomputable def pairSum {s : ℕ} (d tw t1 v : ℕ) (G : SimpleGraph (Fin 9)) (r : Fin s ↪ Fin 9) : ℤ :=
  ∑ p ∈ ((univ.image r)ᶜ).powersetCard d ×ˢ ((univ.image r)ᶜ).powersetCard d,
    wCoeff d (p.1 ∩ p.2).card * (uZ v d tw t1 G r p.1 * uZ v d tw t1 G r p.2)

private noncomputable def Wsos {s : ℕ} (d tw K g : ℕ) (td : TD) (r : Fin s ↪ Fin 9) : ℤ :=
  ((TD.vecs td).map fun v => (K : ℤ) * pairSum d tw (TD.t1 td) v (graphOfNat 9 g) r).sum

private noncomputable def W7 (K g : ℕ) (td : TD) (r : Fin 7 ↪ Fin 9) : ℤ :=
  Wsos 1 8 K g td r +
  ((TD.cuts td).map fun c => ((Cut2.mu c) : ℤ) * ∑ x ∈ (univ.image r)ᶜ, ∑ y ∈ ((univ.image r)ᶜ).erase x,
      cutT 52 (graphOfNat 9 g) (graphOfNat 7 (TD.sig td)) (Pz c) (Poz c) r x y).sum +
  ∑ x ∈ (univ.image r)ᶜ, ∑ y ∈ ((univ.image r)ᶜ).erase x,
      edgeT (graphOfNat 9 g) (graphOfNat 7 (TD.sig td)) (((TD.eap td) : ℤ) - (TD.ean td)) (((TD.ebp td) : ℤ) - (TD.ebn td)) r x y

lemma foldAcc_ge_mem {α : Type} (f : α → Nat → Nat) (val : α → ℤ) :
    ∀ (l : List α), (∀ x ∈ l, ∀ acc : Nat, (acc : ℤ) + val x ≤ (f x acc : ℤ)) →
      ∀ (acc : Nat), (acc : ℤ) + (l.map val).sum ≤ (foldAcc f l acc : ℤ) := by
  intro l
  induction l with
  | nil => intro _ acc; simp [foldAcc]
  | cons x xs ih =>
    intro hf acc
    simp only [foldAcc, List.map_cons, List.sum_cons]
    have := ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) (f x acc)
    have := hf x (List.mem_cons_self ..) acc
    linarith

lemma noRows_spec {vecs : List ℕ} {cuts : List Cut2} {eap ean ebp ebn : ℕ}
    (h : noRows vecs cuts eap ean ebp ebn = true) :
    vecs = [] ∧ cuts = [] ∧ eap = 0 ∧ ean = 0 ∧ ebp = 0 ∧ ebn = 0 := by
  unfold noRows at h
  cases vecs <;> cases cuts <;> simp at h
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> omega

theorem sosPlace_ok {s d m tw : ℕ} (hd : d ∈ [1, 2, 3, 4]) (hs : s ≤ 9) (hsm : s + m = 9) (htw : tw ≤ 10)
    (As JsP JsN : List (List ℕ)) (hAs : AsOK m d As) (hAsV : AsV m d As) (hJs : JsOK m d JsP JsN) (K : ℕ)
    {g : ℕ} (hsym : isSymLoopless 9 g = true) (td : TD) (hinv : t1Inv s d tw (TD.t1 td) = true)
    (pc : ℕ) (hp : permOK pc = true) (a : ℕ) (ha : isPermPack s a = true) (acc : ℕ) :
    (acc : ℤ) + Wsos d tw K g td ((permOfCode (s := s) a).toEmbedding.trans (rootE pc hp s hs)) ≤
      (foldAcc (fun v acc => stepSpec (planOf m K 524288 (betaAbs d) As JsP) (planOf m K 524288 (betaAbs d) As JsN) v
        (flagsSpec s d tw As g (TD.t1 td) pc a) acc) (TD.vecs td) acc : ℤ) := by
  unfold Wsos pairSum
  exact foldAcc_ge _ _ (fun v acc => sos_step hd hs hsm hsym hp ha htw hinv As JsP JsN hAs hAsV hJs K v acc) (TD.vecs td) acc

theorem place1_ok {g : ℕ} (hsym : isSymLoopless 9 g = true) (ty : ℕ → TD) (nty : ℕ)
    (hinv : ∀ t, t < nty → t1Inv 1 4 6 (TD.t1 (ty t)) = true) :
    PlaceOK 1 (by norm_num) g ty nty (Wsos 4 6 KK1 g) place1 := by
  refine ⟨fun t ht pc hp a ha acc => ?_, fun t ht hnr r => ?_⟩
  · have := sosPlace_ok (s := 1) (d := 4) (m := 8) (tw := 6) (by decide) (by norm_num) (by norm_num) (by norm_num)
      As1 JsP1 JsN1 AsOK1 AsV1 JsOK1 KK1 hsym (ty t) (hinv t ht) pc hp a ha acc
    rw [← planP1_eq, ← planN1_eq] at this
    exact this
  · unfold Wsos; rw [(noRows_spec hnr).1]; simp

theorem place3_ok {g : ℕ} (hsym : isSymLoopless 9 g = true) (ty : ℕ → TD) (nty : ℕ)
    (hinv : ∀ t, t < nty → t1Inv 3 3 9 (TD.t1 (ty t)) = true) :
    PlaceOK 3 (by norm_num) g ty nty (Wsos 3 9 KK3 g) place3 := by
  refine ⟨fun t ht pc hp a ha acc => ?_, fun t ht hnr r => ?_⟩
  · have := sosPlace_ok (s := 3) (d := 3) (m := 6) (tw := 9) (by decide) (by norm_num) (by norm_num) (by norm_num)
      As3 JsP3 JsN3 AsOK3 AsV3 JsOK3 KK3 hsym (ty t) (hinv t ht) pc hp a ha acc
    rw [← planP3_eq, ← planN3_eq] at this
    exact this
  · unfold Wsos; rw [(noRows_spec hnr).1]; simp

theorem place5_ok {g : ℕ} (hsym : isSymLoopless 9 g = true) (ty : ℕ → TD) (nty : ℕ)
    (hinv : ∀ t, t < nty → t1Inv 5 2 10 (TD.t1 (ty t)) = true) :
    PlaceOK 5 (by norm_num) g ty nty (Wsos 2 10 KK5 g) place5 := by
  refine ⟨fun t ht pc hp a ha acc => ?_, fun t ht hnr r => ?_⟩
  · have := sosPlace_ok (s := 5) (d := 2) (m := 4) (tw := 10) (by decide) (by norm_num) (by norm_num) (by norm_num)
      As5 JsP5 JsN5 AsOK5 AsV5 JsOK5 KK5 hsym (ty t) (hinv t ht) pc hp a ha acc
    rw [← planP5_eq, ← planN5_eq] at this
    exact this
  · unfold Wsos; rw [(noRows_spec hnr).1]; simp

theorem place7_ok {g : ℕ} (hsym : isSymLoopless 9 g = true) (ty : ℕ → TD) (nty : ℕ)
    (hinv : ∀ t, t < nty → t1Inv 7 1 8 (TD.t1 (ty t)) = true)
    (hsig : ∀ t, t < nty → isSymLoopless 7 (TD.sig (ty t)) = true)
    (hcut : ∀ t, t < nty → ∀ c ∈ (TD.cuts (ty t)), cutOK (TD.sig (ty t)) c = true)
    (hrr : ∀ t, t < nty → (TD.rr2 (ty t)) = 2 * rrC (TD.sig (ty t))) :
    PlaceOK 7 (by norm_num) g ty nty (W7 KK7 g) place7 := by
  refine ⟨fun t ht pc hp a ha acc => ?_, fun t ht hnr r => ?_⟩
  · rw [place7_eq]
    have h1 := sosPlace_ok (s := 7) (d := 1) (m := 2) (tw := 8) (by decide) (by norm_num) (by norm_num) (by norm_num)
      As7 JsP7 JsN7 AsOK7 AsV7 JsOK7 KK7 hsym (ty t) (hinv t ht) pc hp a ha acc
    rw [← planP7_eq, ← planN7_eq] at h1
    set A1 := foldAcc (fun v acc => stepSpec planP7 planN7 v (flagsSpec 7 1 8 As7 g (TD.t1 (ty t)) pc a) acc) (TD.vecs (ty t)) acc
    have h2 := foldAcc_ge_mem
      (fun c acc => cutSpec (Cut2.pp c) (Cut2.po c) (Cut2.mu c) (Cut2.rpos c) (Cut2.rneg c) (eSpec 7 g pc 0 1) (bSpec 7 g pc a 0) (bSpec 7 g pc a 1) acc)
      (fun c => ((Cut2.mu c) : ℤ) *
        ∑ x ∈ (univ.image ((permOfCode (s := 7) a).toEmbedding.trans (rootE pc hp 7 (by norm_num))))ᶜ,
          ∑ y ∈ ((univ.image ((permOfCode (s := 7) a).toEmbedding.trans (rootE pc hp 7 (by norm_num))))ᶜ).erase x,
            cutT 52 (graphOfNat 9 g) (graphOfNat 7 (TD.sig (ty t))) (Pz c) (Poz c)
              ((permOfCode (s := 7) a).toEmbedding.trans (rootE pc hp 7 (by norm_num))) x y)
      (TD.cuts (ty t)) (fun c hc acc => cut_step hsym hp ha (hsig t ht) c (hcut t ht c hc) acc) A1
    set A2 := foldAcc
      (fun c acc => cutSpec (Cut2.pp c) (Cut2.po c) (Cut2.mu c) (Cut2.rpos c) (Cut2.rneg c) (eSpec 7 g pc 0 1) (bSpec 7 g pc a 0) (bSpec 7 g pc a 1) acc)
      (TD.cuts (ty t)) A1
    have h3 := edge_step hsym hp ha (hsig t ht) (TD.eap (ty t)) (TD.ean (ty t)) (TD.ebp (ty t)) (TD.ebn (ty t)) (TD.rr2 (ty t)) (hrr t ht) A2
    unfold W7
    linarith
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := noRows_spec hnr
    unfold W7 Wsos edgeT
    rw [h1, h2, h3, h4, h5, h6]
    simp
end

section
open Finset SimpleGraph
open scoped Classical

/-! F_total on 9-vertex graphs and its symmetrisation -/

private noncomputable def ugr {s : ℕ} (hs : s ≤ 9) (v d tw t1 : ℕ) : SimpleGraph (Fin 9) → Finset (Fin 9) → ℤ :=
  fun H S => uZ v d tw t1 H (Fin.castLEEmb hs) S

private noncomputable def Fsos {s d : ℕ} (hsd : s + 2 * d = 9) (tw K : ℕ) (ty : ℕ → TD) (nty : ℕ)
    (H : SimpleGraph (Fin 9)) : ℤ :=
  ∑ t ∈ Finset.range nty, ((TD.vecs (ty t)).map fun v =>
    (K : ℤ) * F_sos9 hsd (graphOfNat s (TD.sig (ty t))) (ugr (s := s) (by omega) v d tw (TD.t1 (ty t))) H).sum

private noncomputable def F7x (ty : ℕ → TD) (nty : ℕ) (H : SimpleGraph (Fin 9)) : ℤ :=
  ∑ t ∈ Finset.range nty, (((TD.cuts (ty t)).map fun c =>
      ((Cut2.mu c) : ℤ) * F_cut7 52 (graphOfNat 7 (TD.sig (ty t))) (Pz c) (Poz c) H).sum +
    F_r7_eb (graphOfNat 7 (TD.sig (ty t))) (((TD.eap (ty t)) : ℤ) - (TD.ean (ty t))) (((TD.ebp (ty t)) : ℤ) - (TD.ebn (ty t))) H)

lemma list_sum_comm {α β : Type} (L : List α) (T : Finset β) (f : α → β → ℤ) :
    (∑ x ∈ T, (L.map fun a => f a x).sum) = (L.map fun a => ∑ x ∈ T, f a x).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

lemma symm_Fsos {s d : ℕ} (hsd : s + 2 * d = 9) (hd4 : d ≤ 4) (tw K g : ℕ) (ty : ℕ → TD) (nty : ℕ)
    (hinv : ∀ t, t < nty → t1Inv s d tw (TD.t1 (ty t)) = true) :
    (∑ π : Equiv.Perm (Fin 9), Fsos hsd tw K ty nty ((graphOfNat 9 g).comap π)) =
      Tot (s := s) g ty nty (Wsos d tw K g) := by
  unfold Fsos Tot Wsos
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [list_sum_comm, list_sum_comm]
  refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  rw [symm_sos9_eq hsd (graphOfNat 9 g) (graphOfNat s (TD.sig (ty t))) (ugr (s := s) (by omega) v d tw (TD.t1 (ty t)))
    (fun r A => uZ v d tw (TD.t1 (ty t)) (graphOfNat 9 g) r A)
    (fun e S _ => by
      unfold ugr uZ
      rw [natIdx_comap hd4 (hinv t (Finset.mem_range.1 ht))])]
  rfl

lemma symm_F7x (g : ℕ) (ty : ℕ → TD) (nty : ℕ) :
    (∑ π : Equiv.Perm (Fin 9), F7x ty nty ((graphOfNat 9 g).comap π)) =
      Tot g ty nty (fun td r =>
        ((TD.cuts td).map fun c => ((Cut2.mu c) : ℤ) * ∑ x ∈ (univ.image r)ᶜ, ∑ y ∈ ((univ.image r)ᶜ).erase x,
            cutT 52 (graphOfNat 9 g) (graphOfNat 7 (TD.sig td)) (Pz c) (Poz c) r x y).sum +
        ∑ x ∈ (univ.image r)ᶜ, ∑ y ∈ ((univ.image r)ᶜ).erase x,
            edgeT (graphOfNat 9 g) (graphOfNat 7 (TD.sig td)) (((TD.eap td) : ℤ) - (TD.ean td)) (((TD.ebp td) : ℤ) - (TD.ebn td)) r x y) := by
  unfold F7x Tot
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, list_sum_comm, list_sum_comm]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum, symm_cut7_eq]
    rfl
  · rw [symm_r7_eb_eq]
    rfl

lemma Tot_add {s : ℕ} (g : ℕ) (ty : ℕ → TD) (nty : ℕ) (W1 W2 : TD → (Fin s ↪ Fin 9) → ℤ) :
    Tot g ty nty (fun td r => W1 td r + W2 td r) = Tot g ty nty W1 + Tot g ty nty W2 := by
  unfold Tot
  simp only [Finset.sum_add_distrib]

/-- the table checks used by the evaluator soundness -/
private structure TabOK : Prop where
  t1ok : TyOK 1 ty1 1
  t3ok : TyOK 3 ty3 3
  t5ok : TyOK 5 ty5 14
  t7ok : TyOK 7 ty7 107
  inv1 : ∀ t, t < 1 → t1Inv 1 4 6 (TD.t1 (ty1 t)) = true
  inv3 : ∀ t, t < 3 → t1Inv 3 3 9 (TD.t1 (ty3 t)) = true
  inv5 : ∀ t, t < 14 → t1Inv 5 2 10 (TD.t1 (ty5 t)) = true
  inv7 : ∀ t, t < 107 → t1Inv 7 1 8 (TD.t1 (ty7 t)) = true
  cut7 : ∀ t, t < 107 → ∀ c ∈ (TD.cuts (ty7 t)), cutOK (TD.sig (ty7 t)) c = true
  rr7 : ∀ t, t < 107 → (TD.rr2 (ty7 t)) = 2 * rrC (TD.sig (ty7 t))

private noncomputable def F_total (H : SimpleGraph (Fin 9)) : ℤ :=
  Fsos (s := 1) (d := 4) rfl 6 KK1 ty1 1 H + Fsos (s := 3) (d := 3) rfl 9 KK3 ty3 3 H +
  Fsos (s := 5) (d := 2) rfl 10 KK5 ty5 14 H + Fsos (s := 7) (d := 1) rfl 8 KK7 ty7 107 H + F7x ty7 107 H

theorem symm_F_total (tab : TabOK) (g : ℕ) :
    (∑ π : Equiv.Perm (Fin 9), F_total ((graphOfNat 9 g).comap π)) =
      Tot (s := 1) g ty1 1 (Wsos 4 6 KK1 g) + Tot (s := 3) g ty3 3 (Wsos 3 9 KK3 g) +
        Tot (s := 5) g ty5 14 (Wsos 2 10 KK5 g) + Tot g ty7 107 (W7 KK7 g) := by
  unfold F_total
  simp only [Finset.sum_add_distrib]
  rw [symm_Fsos _ (by norm_num) 6 KK1 g ty1 1 tab.inv1, symm_Fsos _ (by norm_num) 9 KK3 g ty3 3 tab.inv3,
    symm_Fsos _ (by norm_num) 10 KK5 g ty5 14 tab.inv5, symm_Fsos _ (by norm_num) 8 KK7 g ty7 107 tab.inv7,
    symm_F7x]
  have hW : Tot g ty7 107 (W7 KK7 g) = Tot (s := 7) g ty7 107 (Wsos 1 8 KK7 g) + Tot (s := 7) g ty7 107 (fun td r =>
        ((TD.cuts td).map fun c => ((Cut2.mu c) : ℤ) * ∑ x ∈ (univ.image r)ᶜ, ∑ y ∈ ((univ.image r)ᶜ).erase x,
            cutT 52 (graphOfNat 9 g) (graphOfNat 7 (TD.sig td)) (Pz c) (Poz c) r x y).sum +
        ∑ x ∈ (univ.image r)ᶜ, ∑ y ∈ ((univ.image r)ᶜ).erase x,
            edgeT (graphOfNat 9 g) (graphOfNat 7 (TD.sig td)) (((TD.eap td) : ℤ) - (TD.ean td)) (((TD.ebp td) : ℤ) - (TD.ebn td)) r x y) := by
    rw [← Tot_add]
    congr 1
    funext td r
    unfold W7
    ring
  rw [hW]
  ring

theorem chkG_neg (tab : TabOK) {g h1 h3 h5 h7 : ℕ} (hsym : isSymLoopless 9 g = true)
    (h : chkG g h1 h3 h5 h7 = true) :
    (∑ π : Equiv.Perm (Fin 9), F_total ((graphOfNat 9 g).comap π)) < 0 := by
  rw [symm_F_total tab]
  unfold chkG sub1 at h
  obtain ⟨_, a1, hk1, hacc1⟩ := sub_total (s := 1) (by norm_num) hsym ty1 1 tab.t1ok (Wsos 4 6 KK1 g) chk1 msk1 place1
    chk1_eq msk1_eq (place1_ok hsym ty1 1 tab.inv1) h1 9 0 0 BIG _ (by decide) h
  unfold sub3 at hk1
  obtain ⟨_, a3, hk3, hacc3⟩ := sub_total (s := 3) (by norm_num) hsym ty3 3 tab.t3ok (Wsos 3 9 KK3 g) chk3 msk3 place3
    chk3_eq msk3_eq (place3_ok hsym ty3 3 tab.inv3) h3 84 0 0 a1 _ (by decide) hk1
  unfold sub5 at hk3
  obtain ⟨_, a5, hk5, hacc5⟩ := sub_total (s := 5) (by norm_num) hsym ty5 14 tab.t5ok (Wsos 2 10 KK5 g) chk5 msk5 place5
    chk5_eq msk5_eq (place5_ok hsym ty5 14 tab.inv5) h5 126 0 0 a3 _ (by decide) hk3
  unfold sub7 at hk5
  obtain ⟨_, a7, hk7, hacc7⟩ := sub_total (s := 7) (by norm_num) hsym ty7 107 tab.t7ok (W7 KK7 g) chk7 msk7 place7
    chk7_eq msk7_eq (place7_ok hsym ty7 107 tab.inv7 tab.t7ok.sym tab.cut7 tab.rr7) h7 36 0 0 a5 _ (by decide) hk5
  have hlt : a7 < BIG := by simpa [Nat.blt_eq] using hk7
  have : (a7 : ℤ) < (BIG : ℤ) := by exact_mod_cast hlt
  linarith
end

section
open Finset SimpleGraph
open scoped Classical

/-! the 25-vertex side and the assembly -/

lemma list_sum_nonneg {α : Type} (L : List α) (f : α → ℤ) (h : ∀ a ∈ L, 0 ≤ f a) : 0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma Fsos_nonneg {s d : ℕ} (hsd : s + 2 * d = 9) (hd4 : d ≤ 4) (tw K : ℕ) (ty : ℕ → TD) (nty : ℕ)
    (hinv : ∀ t, t < nty → t1Inv s d tw (TD.t1 (ty t)) = true) (H : SimpleGraph (Fin 25)) :
    0 ≤ ∑ e : Fin 9 ↪ Fin 25, Fsos hsd tw K ty nty (H.comap e) := by
  unfold Fsos
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun t ht => ?_
  rw [list_sum_comm]
  refine list_sum_nonneg _ _ fun v _ => ?_
  rw [← Finset.mul_sum]
  refine mul_nonneg (by positivity) ?_
  exact sum_sos9_nonneg hsd H (graphOfNat s (TD.sig (ty t))) (ugr (s := s) (by omega) v d tw (TD.t1 (ty t)))
    (fun r A => uZ v d tw (TD.t1 (ty t)) H r A)
    (fun e S _ => by
      unfold ugr uZ
      rw [natIdx_comap hd4 (hinv t (Finset.mem_range.1 ht))])

lemma F7x_nonneg (ty : ℕ → TD) (nty : ℕ) (hcut : ∀ t, t < nty → ∀ c ∈ (TD.cuts (ty t)), cutOK (TD.sig (ty t)) c = true)
    (H : SimpleGraph (Fin 25)) (hbad : ∀ c : Fin 25 → Bool, 52 ≤ bad25 H c)
    (hedge : ∀ t, t < nty →
      0 ≤ (((TD.eap (ty t)) : ℤ) - (TD.ean (ty t))) * (vol25 H : ℤ) + (((TD.ebp (ty t)) : ℤ) - (TD.ebn (ty t)))) :
    0 ≤ ∑ e : Fin 9 ↪ Fin 25, F7x ty nty (H.comap e) := by
  unfold F7x
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun t ht => ?_
  rw [Finset.sum_add_distrib, list_sum_comm]
  refine add_nonneg (list_sum_nonneg _ _ fun c hc => ?_) ?_
  · rw [← Finset.mul_sum]
    refine mul_nonneg (by positivity) ?_
    have hc' := hcut t (Finset.mem_range.1 ht) c hc
    exact sum_cut7_nonneg 52 H hbad (graphOfNat 7 (TD.sig (ty t))) (Pz c) (Poz c) (Pz_bound hc') (Poz_bound hc')
  · exact sum_r7_eb_nonneg H (graphOfNat 7 (TD.sig (ty t))) _ _ (hedge t (Finset.mem_range.1 ht))

/-- edge rows are valid on the whole window [elo, ehi] -/
private noncomputable def EdgeOK (elo ehi : ℕ) : Prop :=
  ∀ t, t < 107 →
    0 ≤ (((TD.eap (ty7 t)) : ℤ) - (TD.ean (ty7 t))) * (2 * (elo : ℤ)) + (((TD.ebp (ty7 t)) : ℤ) - (TD.ebn (ty7 t))) ∧
    0 ≤ (((TD.eap (ty7 t)) : ℤ) - (TD.ean (ty7 t))) * (2 * (ehi : ℤ)) + (((TD.ebp (ty7 t)) : ℤ) - (TD.ebn (ty7 t)))

theorem sum_F_total_nonneg (tab : TabOK) (elo ehi : ℕ) (hedge : EdgeOK elo ehi) (H : SimpleGraph (Fin 25))
    (hv1 : 2 * elo ≤ vol25 H) (hv2 : vol25 H ≤ 2 * ehi) (hbad : ∀ c : Fin 25 → Bool, 52 ≤ bad25 H c) :
    0 ≤ ∑ e : Fin 9 ↪ Fin 25, F_total (H.comap e) := by
  unfold F_total
  simp only [Finset.sum_add_distrib]
  have h1 := Fsos_nonneg (s := 1) (d := 4) rfl (by norm_num) 6 KK1 ty1 1 tab.inv1 H
  have h3 := Fsos_nonneg (s := 3) (d := 3) rfl (by norm_num) 9 KK3 ty3 3 tab.inv3 H
  have h5 := Fsos_nonneg (s := 5) (d := 2) rfl (by norm_num) 10 KK5 ty5 14 tab.inv5 H
  have h7 := Fsos_nonneg (s := 7) (d := 1) rfl (by norm_num) 8 KK7 ty7 107 tab.inv7 H
  have hx := F7x_nonneg ty7 107 tab.cut7 H hbad (fun t ht => by
    obtain ⟨e1, e2⟩ := hedge t ht
    have hv1' : (2 * (elo : ℤ)) ≤ (vol25 H : ℤ) := by exact_mod_cast hv1
    have hv2' : (vol25 H : ℤ) ≤ 2 * (ehi : ℤ) := by exact_mod_cast hv2
    by_cases ha : 0 ≤ (((TD.eap (ty7 t)) : ℤ) - (TD.ean (ty7 t)))
    · nlinarith
    · nlinarith)
  linarith

lemma comap_cliqueFree {M N : ℕ} (e : Fin M ↪ Fin N) {G : SimpleGraph (Fin N)} (h : G.CliqueFree 3) :
    (G.comap e).CliqueFree 3 :=
  SimpleGraph.CliqueFree.comap ⟨(SimpleGraph.Embedding.comap e G).toCopy⟩ h

theorem final_contra (tab : TabOK) (elo ehi : ℕ) (hedge : EdgeOK elo ehi)
    (hneg : ∀ G9 : SimpleGraph (Fin 9), G9.CliqueFree 3 →
      (∑ π : Equiv.Perm (Fin 9), F_total (G9.comap π)) < 0)
    (G : SimpleGraph (Fin 25)) (hG : G.CliqueFree 3) (hv1 : 2 * elo ≤ vol25 G) (hv2 : vol25 G ≤ 2 * ehi)
    (hbad : ∀ c : Fin 25 → Bool, 52 ≤ bad25 G c) : False := by
  have hnn := sum_F_total_nonneg tab elo ehi hedge G hv1 hv2 hbad
  have hsym := sum_emb_symm G F_total
  have hneg_each : ∀ e ∈ (Finset.univ : Finset (Fin 9 ↪ Fin 25)),
      (∑ π : Equiv.Perm (Fin 9), F_total ((G.comap e).comap π)) < 0 := fun e _ =>
    hneg (G.comap e) (comap_cliqueFree e hG)
  have hne : (Finset.univ : Finset (Fin 9 ↪ Fin 25)).Nonempty :=
    ⟨Fin.castLEEmb (by decide : 9 ≤ 25), Finset.mem_univ _⟩
  have hlt : (∑ e : Fin 9 ↪ Fin 25, ∑ π : Equiv.Perm (Fin 9), F_total ((G.comap e).comap π)) < 0 := by
    have h := Finset.sum_lt_sum_of_nonempty hne
      (f := fun e : Fin 9 ↪ Fin 25 => ∑ π : Equiv.Perm (Fin 9), F_total ((G.comap e).comap π))
      (g := fun _ => (0 : ℤ)) hneg_each
    simpa using h
  omega

theorem neg_of_canon (tab : TabOK) (gr : ℕ → ℕ) (n : ℕ)
    (hcanon : ∀ G9 : SimpleGraph (Fin 9), G9.CliqueFree 3 →
      ∃ i, i < n ∧ ∃ π : Equiv.Perm (Fin 9), G9 = (graphOfNat 9 (gr i)).comap π)
    (hsym : ∀ i, i < n → isSymLoopless 9 (gr i) = true)
    (hpass : ∀ i, i < n → ∃ h1 h3 h5 h7 : ℕ, chkG (gr i) h1 h3 h5 h7 = true)
    (G9 : SimpleGraph (Fin 9)) (hG : G9.CliqueFree 3) :
    (∑ π : Equiv.Perm (Fin 9), F_total (G9.comap π)) < 0 := by
  obtain ⟨i, hi, ρ, rfl⟩ := hcanon G9 hG
  obtain ⟨h1, h3, h5, h7, hc⟩ := hpass i hi
  have hre : (∑ π : Equiv.Perm (Fin 9), F_total (((graphOfNat 9 (gr i)).comap ρ).comap π)) =
      ∑ π : Equiv.Perm (Fin 9), F_total ((graphOfNat 9 (gr i)).comap π) := by
    refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun π => rfl
  rw [hre]
  exact chkG_neg tab (hsym i hi) hc

lemma vol25_eq (G:SimpleGraph (Fin 25)) [Fintype G.edgeSet]:vol25 G=2*G.edgeFinset.card:=by
  have h:vol25 G=∑ u,G.degree u:=by
    unfold vol25
    refine sum_congr rfl fun u _=>?_
    rw[← G.card_neighborFinset_eq_degree,Finset.sum_boole,Nat.cast_id]
    congr 1;ext v;simp[SimpleGraph.mem_neighborFinset]
  rw[h,G.sum_degrees_eq_twice_card_edges]
  congr!
lemma bad25_eq (G:SimpleGraph (Fin 25)) [Fintype G.edgeSet] (S:Finset (Fin 25))
    [DecidablePred fun e:Sym2 (Fin 25)=>∀ x∈ e,∀ y∈ e,(x∈ S↔y∈ S)] :
    bad25 G (fun v=>decide (v∈ S)) =
      2*(G.edgeFinset.filter (fun e=>∀ x∈ e,∀ y∈ e,(x∈ S↔y∈ S))).card:=by
  let K:SimpleGraph (Fin 25) :=
    { Adj:=fun u v=>G.Adj u v∧(u∈ S↔v∈ S)
      symm:=⟨fun _ _ h=>⟨(G.adj_comm _ _).1 h.1,h.2.symm⟩⟩
      loopless:=⟨fun _ h=>G.loopless.irrefl _ h.1⟩ }
  have hK:K.edgeFinset=G.edgeFinset.filter (fun e=>∀ x∈ e,∀ y∈ e,(x∈ S↔y∈ S)):=by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only[mem_edgeFinset,mem_edgeSet,Finset.mem_filter,Sym2.mem_iff,K]
      constructor
      · rintro ⟨h1,h2⟩
        refine ⟨h1,?_⟩
        rintro a (rfl | rfl) b (rfl | rfl) <;> tauto
      · rintro ⟨h1,h2⟩
        exact ⟨h1,h2 x (Or.inl rfl) y (Or.inr rfl)⟩
  rw[← hK,←K.sum_degrees_eq_twice_card_edges]
  unfold bad25
  refine sum_congr rfl fun u _=>?_
  rw[← K.card_neighborFinset_eq_degree,Finset.sum_boole,Nat.cast_id]
  congr 1;ext v;simp[K,SimpleGraph.mem_neighborFinset]
end

section
open Finset SimpleGraph
open scoped Classical

/-! computable fingerprints and the table checks -/

private noncomputable def degInList (g : Nat) (S : List Nat) (v : Nat) : Nat :=
  (S.map fun u => if adj8 g v u then 1 else 0).sum

private noncomputable def vCodeInList (g : Nat) (S : List Nat) (v : Nat) : Nat :=
  32 * degInList g S v + (S.map fun u => if adj8 g v u then degInList g S u else 0).sum

private noncomputable def insNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insNat x ys

private noncomputable def insSort : List Nat → List Nat
  | [] => []
  | x :: xs => evalNat x fun x => insNat x (insSort xs)

lemma insNat_perm (x : Nat) : ∀ L : List Nat, (insNat x L).Perm (x :: L)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insNat; split_ifs
    · exact List.Perm.refl _
    · exact ((insNat_perm x ys).cons y).trans (List.Perm.swap x y ys)

lemma insNat_pairwise (x : Nat) : ∀ L : List Nat, L.Pairwise (· ≤ ·) → (insNat x L).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    unfold insNat; split_ifs with hxy
    · rw [List.pairwise_cons] at h ⊢
      refine ⟨fun z hz => ?_, List.pairwise_cons.2 h⟩
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact hxy
      · exact le_trans hxy (h.1 z hz')
    · rw [List.pairwise_cons] at h ⊢
      refine ⟨fun z hz => ?_, insNat_pairwise x ys h.2⟩
      have hz' : z ∈ x :: ys := (insNat_perm x ys).subset hz
      rcases List.mem_cons.1 hz' with rfl | hz''
      · omega
      · exact h.1 z hz''

lemma insSort_eq_mergeSort (L : List Nat) : insSort L = L.mergeSort (· ≤ ·) := by
  have hpw : (insSort L).Pairwise (· ≤ ·) := by
    induction L with
    | nil => exact List.Pairwise.nil
    | cons x xs ih => unfold insSort; rw [evalNat_eq]; exact insNat_pairwise x (insSort xs) ih
  have hp : (insSort L).Perm L := by
    clear hpw
    induction L with
    | nil => exact List.Perm.refl _
    | cons x xs ih => unfold insSort; rw [evalNat_eq]; exact (insNat_perm x (insSort xs)).trans (ih.cons x)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    hpw (List.pairwise_mergeSort' _ _) (hp.trans (List.mergeSort_perm _ _).symm)

private noncomputable def fpC (s g : Nat) : Nat :=
  packList256 (insSort ((List.range s).map (vCodeInList g (List.range s)))).reverse

lemma sum_fin_eq_list_map {s : ℕ} (f : Fin s → ℕ) :
    (∑ i : Fin s, f i) = ((List.finRange s).map f).sum := by
  have h1 : (Finset.univ : Finset (Fin s)).val = ↑(List.finRange s) := by
    ext x; simp [List.count_finRange]
  simp only [Finset.sum, h1, Multiset.map_coe, Multiset.sum_coe]

lemma range_eq_finRange_map (s : ℕ) : List.range s = (List.finRange s).map fun i => i.val := by
  simp [List.map_coe_finRange_eq_range]

lemma map_range_fin (s : ℕ) (F : ℕ → ℕ) :
    (List.range s).map F = (List.finRange s).map fun i => F i.val := by
  rw [range_eq_finRange_map, List.map_map]; rfl

lemma fpC_eq_fpGraph {s g : ℕ} (hsym : isSymLoopless s g = true) :
    fpC s g = fpGraph (graphOfNat s g) := by
  have hS : List.range s = (List.finRange s).map fun i => i.val := range_eq_finRange_map s
  have hdeg : ∀ i : Fin s, degInList g (List.range s) i.val =
      ∑ j : Fin s, if (graphOfNat s g).Adj i j then 1 else 0 := by
    intro i; unfold degInList
    rw [sum_fin_eq_list_map, hS]
    simp only [List.map_map]
    congr 1; refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, graphOfNat_adj_iff hsym]
  have hvc : ∀ i : Fin s, vCodeInList g (List.range s) i.val = vCode (graphOfNat s g) i := by
    intro i; unfold vCodeInList vCode
    rw [hdeg i]; congr 1
    rw [sum_fin_eq_list_map]
    have hmapS : ((List.range s).map fun u => if adj8 g i.val u then degInList g (List.range s) u else 0) =
        (List.finRange s).map fun j => if adj8 g i.val j.val then degInList g (List.range s) j.val else 0 :=
      map_range_fin s _
    rw [hmapS]
    congr 1; refine List.map_congr_left fun j _ => ?_
    simp only [hdeg j, graphOfNat_adj_iff hsym]
  unfold fpC fpGraph
  rw [insSort_eq_mergeSort]
  have huniv : (Finset.univ : Finset (Fin s)).val = ↑(List.finRange s) := by
    ext x; simp [List.count_finRange]
  rw [huniv, Multiset.map_coe, Multiset.coe_sort]
  congr 3
  have hmapS2 : (List.range s).map (vCodeInList g (List.range s)) =
      (List.finRange s).map fun i => vCodeInList g (List.range s) i.val :=
    map_range_fin s _
  rw [hmapS2]
  exact List.map_congr_left fun i _ => hvc i

/-- per-type check, block s -/
private noncomputable def tyChk (s d tw : ℕ) (td : TD) : Bool :=
  isSymLoopless s (TD.sig td) && (autListOk s (TD.sig td) (TD.auts td) && t1Inv s d tw (TD.t1 td))

private noncomputable def fpChk (s : ℕ) (ty : ℕ → TD) (nty : ℕ) : Bool :=
  (List.range nty).all fun t => (List.range t).all fun t' => fpC s (TD.sig (ty t)) != fpC s (TD.sig (ty t'))

private noncomputable def cutChk (td : TD) : Bool :=
  (TD.cuts td).all (fun c => cutOK (TD.sig td) c) && (TD.rr2 td) == 2 * rrC (TD.sig td)

private noncomputable def edgeChk (v : ℕ) (td : TD) : Bool :=
  Nat.ble ((TD.ean td) * v + (TD.ebn td)) ((TD.eap td) * v + (TD.ebp td))

lemma TyOK_of_chk {s d tw : ℕ} {ty : ℕ → TD} {nty : ℕ}
    (h1 : ∀ t, t < nty → tyChk s d tw (ty t) = true) (h2 : fpChk s ty nty = true) :
    TyOK s ty nty ∧ ∀ t, t < nty → t1Inv s d tw (TD.t1 (ty t)) = true := by
  have hh : ∀ t, t < nty → isSymLoopless s (TD.sig (ty t)) = true ∧ autListOk s (TD.sig (ty t)) (TD.auts (ty t)) = true ∧
      t1Inv s d tw (TD.t1 (ty t)) = true := by
    intro t ht
    have := h1 t ht
    unfold tyChk at this
    simpa only [Bool.and_eq_true] using this
  refine ⟨⟨fun t ht => (hh t ht).1, fun t ht => (hh t ht).2.1, fun t ht t' ht' hne => ?_⟩, fun t ht => (hh t ht).2.2⟩
  rw [← fpC_eq_fpGraph (hh t ht).1, ← fpC_eq_fpGraph (hh t' ht').1]
  unfold fpChk at h2
  simp only [List.all_eq_true, List.mem_range, bne_iff_ne] at h2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact (h2 t' ht' t hlt).symm
  · exact h2 t ht t' hgt

lemma cutChk_spec {td : TD} (h : cutChk td = true) :
    (∀ c ∈ (TD.cuts td), cutOK (TD.sig td) c = true) ∧ (TD.rr2 td) = 2 * rrC (TD.sig td) := by
  unfold cutChk at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h

lemma edgeChk_spec {v : ℕ} {td : TD} (h : edgeChk v td = true) :
    0 ≤ (((TD.eap td) : ℤ) - (TD.ean td)) * (v : ℤ) + (((TD.ebp td) : ℤ) - (TD.ebn td)) := by
  unfold edgeChk at h
  have := Nat.le_of_ble_eq_true h
  have h' : (((TD.ean td) * v + (TD.ebn td) : ℕ) : ℤ) ≤ (((TD.eap td) * v + (TD.ebp td) : ℕ) : ℤ) := by exact_mod_cast this
  push_cast at h'
  linarith
end

section
open Finset SimpleGraph
open scoped Classical

/-! table checks as Bool statements over ranges -/

private noncomputable def allR (lo hi : Nat) (f : Nat → Bool) : Bool := (List.range (hi - lo)).all fun d => f (lo + d)

lemma allR_spec {lo hi : Nat} {f : Nat → Bool} (h : allR lo hi f = true) (t : Nat) (h1 : lo ≤ t) (h2 : t < hi) :
    f t = true := by
  unfold allR at h
  simp only [List.all_eq_true, List.mem_range] at h
  have := h (t - lo) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this

private noncomputable def edgeChk2 (elo ehi : Nat) (td : TD) : Bool := edgeChk (2 * elo) td && edgeChk (2 * ehi) td

theorem EdgeOK_of {elo ehi : ℕ} (h : ∀ t, t < 107 → edgeChk2 elo ehi (ty7 t) = true) : EdgeOK elo ehi := by
  intro t ht
  have := h t ht
  unfold edgeChk2 at this
  rw [Bool.and_eq_true] at this
  have h1 := edgeChk_spec this.1
  have h2 := edgeChk_spec this.2
  push_cast at h1 h2
  exact ⟨h1, h2⟩

theorem TabOK_of
    (c1 : ∀ t, t < 1 → tyChk 1 4 6 (ty1 t) = true) (f1 : fpChk 1 ty1 1 = true)
    (c3 : ∀ t, t < 3 → tyChk 3 3 9 (ty3 t) = true) (f3 : fpChk 3 ty3 3 = true)
    (c5 : ∀ t, t < 14 → tyChk 5 2 10 (ty5 t) = true) (f5 : fpChk 5 ty5 14 = true)
    (c7 : ∀ t, t < 107 → tyChk 7 1 8 (ty7 t) = true) (f7 : fpChk 7 ty7 107 = true)
    (cc : ∀ t, t < 107 → cutChk (ty7 t) = true) : TabOK :=
  { t1ok := (TyOK_of_chk c1 f1).1
    t3ok := (TyOK_of_chk c3 f3).1
    t5ok := (TyOK_of_chk c5 f5).1
    t7ok := (TyOK_of_chk c7 f7).1
    inv1 := (TyOK_of_chk c1 f1).2
    inv3 := (TyOK_of_chk c3 f3).2
    inv5 := (TyOK_of_chk c5 f5).2
    inv7 := (TyOK_of_chk c7 f7).2
    cut7 := fun t ht => (cutChk_spec (cc t ht)).1
    rr7 := fun t ht => (cutChk_spec (cc t ht)).2 }
end

section
/-! chunked form of the automorphism-list check for types with many automorphisms -/

private noncomputable def ndB (M : Nat) : List Nat → Nat → (Nat → Bool) → Bool
  | [], acc, k => k acc
  | x :: xs, acc, k => !Nat.testBit acc (x % M) && evalNat (acc ||| (1 <<< (x % M))) fun acc' => ndB M xs acc' k

lemma ndB_sound (M : Nat) : ∀ (L : List Nat) (acc : Nat) (k : Nat → Bool), ndB M L acc k = true →
    listNodup L = true ∧ ∀ y ∈ L, Nat.testBit acc (y % M) = false
  | [], acc, k, _ => ⟨rfl, fun y hy => absurd hy List.not_mem_nil⟩
  | x :: xs, acc, k, h => by
    unfold ndB at h
    rw [evalNat_eq, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : Nat.testBit acc (x % M) = false := by simpa using h1
    obtain ⟨ih1, ih2⟩ := ndB_sound M xs _ k h2
    have hx : x ∉ xs := fun hm => by
      have h3 := ih2 x hm
      rw [Nat.testBit_or, Nat.testBit_shiftLeft] at h3
      simp at h3
    refine ⟨?_, ?_⟩
    · unfold listNodup
      rw [Bool.and_eq_true]
      exact ⟨by simpa using hx, ih1⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact h1'
      · have h3 := ih2 y hy'
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at h3
        exact h3.1

lemma ndB_append (M : Nat) (c : Nat) (k : Nat → Bool) (B : List Nat) : ∀ (A : List Nat) (acc : Nat),
    ndB M A acc (fun a' => Nat.beq a' c) = true → ndB M B c k = true → ndB M (A ++ B) acc k = true
  | [], acc, h1, h2 => by
    unfold ndB at h1
    have e : acc = c := Nat.eq_of_beq_eq_true h1
    subst e
    exact h2
  | x :: xs, acc, h1, h2 => by
    show ndB M (x :: (xs ++ B)) acc k = true
    unfold ndB at h1 ⊢
    rw [evalNat_eq, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ndB_append M c k B xs _ h1.2 h2⟩

lemma ndB_chunk (M : Nat) (L : List Nat) (a n acc c : Nat) (k : Nat → Bool)
    (h1 : ndB M ((L.drop a).take n) acc (fun a' => Nat.beq a' c) = true)
    (h2 : ndB M (L.drop (a + n)) c k = true) : ndB M (L.drop a) acc k = true := by
  have e : L.drop a = (L.drop a).take n ++ L.drop (a + n) := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [e]
  exact ndB_append M c k _ _ _ h1 h2

lemma all_chunk (f : Nat → Bool) (L : List Nat) (a n : Nat)
    (h1 : ((L.drop a).take n).all f = true) (h2 : (L.drop (a + n)).all f = true) : (L.drop a).all f = true := by
  have e : L.drop a = (L.drop a).take n ++ L.drop (a + n) := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [e, List.all_append, h1, h2]
  rfl

lemma rf7 : ∀ v, v < 7 → ∀ w, w ∈ removeFirst v (List.range 7) → w < 7 ∧ w ≠ v := by decide

lemma checkAutBT_succ (g : Nat) (L : List Nat) (fuel : Nat) (acc rem : List Nat) :
    checkAutBT g L (fuel + 1) acc rem =
      rem.all fun v => !compatRev g acc.length v acc || checkAutBT g L fuel (v :: acc) (removeFirst v rem) := rfl

lemma autBT7_split (g : Nat) (L : List Nat)
    (h : ∀ v, v < 7 → ∀ w, w < 7 → w ≠ v →
      checkAutBT g L 5 [w, v] (removeFirst w (removeFirst v (List.range 7))) = true) :
    checkAutBT g L 7 [] (List.range 7) = true := by
  rw [show checkAutBT g L 7 [] (List.range 7) = _ from checkAutBT_succ g L 6 [] (List.range 7)]
  rw [List.all_eq_true]
  intro v hv
  rw [Bool.or_eq_true]
  right
  rw [show checkAutBT g L 6 [v] (removeFirst v (List.range 7)) = _ from
    checkAutBT_succ g L 5 [v] (removeFirst v (List.range 7))]
  rw [List.all_eq_true]
  intro w hw
  rw [Bool.or_eq_true]
  right
  have hv7 : v < 7 := List.mem_range.1 hv
  have hw' := rf7 v hv7 w hw
  exact h v hv7 w hw'.1 hw'.2

lemma autBT7_of (g : Nat) (L : List Nat)
    (h_0_1 : checkAutBT g L 5 [1, 0] (removeFirst 1 (removeFirst 0 (List.range 7))) = true)
    (h_0_2 : checkAutBT g L 5 [2, 0] (removeFirst 2 (removeFirst 0 (List.range 7))) = true)
    (h_0_3 : checkAutBT g L 5 [3, 0] (removeFirst 3 (removeFirst 0 (List.range 7))) = true)
    (h_0_4 : checkAutBT g L 5 [4, 0] (removeFirst 4 (removeFirst 0 (List.range 7))) = true)
    (h_0_5 : checkAutBT g L 5 [5, 0] (removeFirst 5 (removeFirst 0 (List.range 7))) = true)
    (h_0_6 : checkAutBT g L 5 [6, 0] (removeFirst 6 (removeFirst 0 (List.range 7))) = true)
    (h_1_0 : checkAutBT g L 5 [0, 1] (removeFirst 0 (removeFirst 1 (List.range 7))) = true)
    (h_1_2 : checkAutBT g L 5 [2, 1] (removeFirst 2 (removeFirst 1 (List.range 7))) = true)
    (h_1_3 : checkAutBT g L 5 [3, 1] (removeFirst 3 (removeFirst 1 (List.range 7))) = true)
    (h_1_4 : checkAutBT g L 5 [4, 1] (removeFirst 4 (removeFirst 1 (List.range 7))) = true)
    (h_1_5 : checkAutBT g L 5 [5, 1] (removeFirst 5 (removeFirst 1 (List.range 7))) = true)
    (h_1_6 : checkAutBT g L 5 [6, 1] (removeFirst 6 (removeFirst 1 (List.range 7))) = true)
    (h_2_0 : checkAutBT g L 5 [0, 2] (removeFirst 0 (removeFirst 2 (List.range 7))) = true)
    (h_2_1 : checkAutBT g L 5 [1, 2] (removeFirst 1 (removeFirst 2 (List.range 7))) = true)
    (h_2_3 : checkAutBT g L 5 [3, 2] (removeFirst 3 (removeFirst 2 (List.range 7))) = true)
    (h_2_4 : checkAutBT g L 5 [4, 2] (removeFirst 4 (removeFirst 2 (List.range 7))) = true)
    (h_2_5 : checkAutBT g L 5 [5, 2] (removeFirst 5 (removeFirst 2 (List.range 7))) = true)
    (h_2_6 : checkAutBT g L 5 [6, 2] (removeFirst 6 (removeFirst 2 (List.range 7))) = true)
    (h_3_0 : checkAutBT g L 5 [0, 3] (removeFirst 0 (removeFirst 3 (List.range 7))) = true)
    (h_3_1 : checkAutBT g L 5 [1, 3] (removeFirst 1 (removeFirst 3 (List.range 7))) = true)
    (h_3_2 : checkAutBT g L 5 [2, 3] (removeFirst 2 (removeFirst 3 (List.range 7))) = true)
    (h_3_4 : checkAutBT g L 5 [4, 3] (removeFirst 4 (removeFirst 3 (List.range 7))) = true)
    (h_3_5 : checkAutBT g L 5 [5, 3] (removeFirst 5 (removeFirst 3 (List.range 7))) = true)
    (h_3_6 : checkAutBT g L 5 [6, 3] (removeFirst 6 (removeFirst 3 (List.range 7))) = true)
    (h_4_0 : checkAutBT g L 5 [0, 4] (removeFirst 0 (removeFirst 4 (List.range 7))) = true)
    (h_4_1 : checkAutBT g L 5 [1, 4] (removeFirst 1 (removeFirst 4 (List.range 7))) = true)
    (h_4_2 : checkAutBT g L 5 [2, 4] (removeFirst 2 (removeFirst 4 (List.range 7))) = true)
    (h_4_3 : checkAutBT g L 5 [3, 4] (removeFirst 3 (removeFirst 4 (List.range 7))) = true)
    (h_4_5 : checkAutBT g L 5 [5, 4] (removeFirst 5 (removeFirst 4 (List.range 7))) = true)
    (h_4_6 : checkAutBT g L 5 [6, 4] (removeFirst 6 (removeFirst 4 (List.range 7))) = true)
    (h_5_0 : checkAutBT g L 5 [0, 5] (removeFirst 0 (removeFirst 5 (List.range 7))) = true)
    (h_5_1 : checkAutBT g L 5 [1, 5] (removeFirst 1 (removeFirst 5 (List.range 7))) = true)
    (h_5_2 : checkAutBT g L 5 [2, 5] (removeFirst 2 (removeFirst 5 (List.range 7))) = true)
    (h_5_3 : checkAutBT g L 5 [3, 5] (removeFirst 3 (removeFirst 5 (List.range 7))) = true)
    (h_5_4 : checkAutBT g L 5 [4, 5] (removeFirst 4 (removeFirst 5 (List.range 7))) = true)
    (h_5_6 : checkAutBT g L 5 [6, 5] (removeFirst 6 (removeFirst 5 (List.range 7))) = true)
    (h_6_0 : checkAutBT g L 5 [0, 6] (removeFirst 0 (removeFirst 6 (List.range 7))) = true)
    (h_6_1 : checkAutBT g L 5 [1, 6] (removeFirst 1 (removeFirst 6 (List.range 7))) = true)
    (h_6_2 : checkAutBT g L 5 [2, 6] (removeFirst 2 (removeFirst 6 (List.range 7))) = true)
    (h_6_3 : checkAutBT g L 5 [3, 6] (removeFirst 3 (removeFirst 6 (List.range 7))) = true)
    (h_6_4 : checkAutBT g L 5 [4, 6] (removeFirst 4 (removeFirst 6 (List.range 7))) = true)
    (h_6_5 : checkAutBT g L 5 [5, 6] (removeFirst 5 (removeFirst 6 (List.range 7))) = true) :
    checkAutBT g L 7 [] (List.range 7) = true := by
  refine autBT7_split g L ?_
  intro v hv w hw hne
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
  have hw' : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by omega
  rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact h_0_1
  · exact h_0_2
  · exact h_0_3
  · exact h_0_4
  · exact h_0_5
  · exact h_0_6
  · exact h_1_0
  · exact absurd rfl hne
  · exact h_1_2
  · exact h_1_3
  · exact h_1_4
  · exact h_1_5
  · exact h_1_6
  · exact h_2_0
  · exact h_2_1
  · exact absurd rfl hne
  · exact h_2_3
  · exact h_2_4
  · exact h_2_5
  · exact h_2_6
  · exact h_3_0
  · exact h_3_1
  · exact h_3_2
  · exact absurd rfl hne
  · exact h_3_4
  · exact h_3_5
  · exact h_3_6
  · exact h_4_0
  · exact h_4_1
  · exact h_4_2
  · exact h_4_3
  · exact absurd rfl hne
  · exact h_4_5
  · exact h_4_6
  · exact h_5_0
  · exact h_5_1
  · exact h_5_2
  · exact h_5_3
  · exact h_5_4
  · exact absurd rfl hne
  · exact h_5_6
  · exact h_6_0
  · exact h_6_1
  · exact h_6_2
  · exact h_6_3
  · exact h_6_4
  · exact h_6_5
  · exact absurd rfl hne

lemma checkAutBT_mono (g : Nat) (L' L : List Nat) (hsub : ∀ c, c ∈ L' → c ∈ L) :
    ∀ (fuel : Nat) (acc rem : List Nat), checkAutBT g L' fuel acc rem = true →
      checkAutBT g L fuel acc rem = true
  | 0, acc, rem, h => by
    unfold checkAutBT at h ⊢
    have h1 : packListPerm acc.reverse ∈ L' := by simpa using h
    have h2 := hsub _ h1
    simpa using h2
  | fuel + 1, acc, rem, h => by
    unfold checkAutBT at h ⊢
    rw [List.all_eq_true] at h ⊢
    intro v hv
    have h1 := h v hv
    rw [Bool.or_eq_true] at h1 ⊢
    rcases h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (checkAutBT_mono g L' L hsub fuel _ _ h2)

lemma allR_of {lo hi : Nat} {f : Nat → Bool} (h : ∀ t, lo ≤ t → t < hi → f t = true) : allR lo hi f = true := by
  unfold allR
  rw [List.all_eq_true]
  intro d hd
  exact h (lo + d) (by omega) (by have := List.mem_range.1 hd; omega)

lemma allR_succ (lo hi : Nat) (f : Nat → Bool) (h1 : f lo = true) (h2 : allR (lo + 1) hi f = true) :
    allR lo hi f = true := by
  refine allR_of fun t ht1 ht2 => ?_
  by_cases e : t = lo
  · rw [e]; exact h1
  · exact allR_spec h2 t (by omega) ht2

lemma allR_nil (lo : Nat) (f : Nat → Bool) : allR lo lo f = true :=
  allR_of fun t ht1 ht2 => absurd ht2 (by omega)

lemma tyChk_of (s d tw : Nat) (td : TD) (h1 : isSymLoopless s (TD.sig td) = true) (h2 : listNodup (TD.auts td) = true)
    (h3 : ((TD.auts td).all fun c => isPermPack s c && isAutPack s (TD.sig td) c) = true)
    (h4 : checkAutBT (TD.sig td) (TD.auts td) s [] (List.range s) = true) (h5 : t1Inv s d tw (TD.t1 td) = true) :
    tyChk s d tw td = true := by
  unfold tyChk autListOk
  rw [evalNat_eq, h1, h2, h3, h4, h5]
  rfl
end


open scoped Classical in
def H1 : Prop := ∀ G9 : SimpleGraph (Fin 9), G9.CliqueFree 3 →
  ∃ i, i < 1897 ∧ ∃ π : Equiv.Perm (Fin 9), G9 = (graphOfNat 9 (gr i)).comap π

def H2 : Prop := (allR 0 1 (fun t => tyChk 1 4 6 (ty1 t)) = true) ∧
  (fpChk 1 ty1 1 = true) ∧
  (allR 0 3 (fun t => tyChk 3 3 9 (ty3 t)) = true) ∧
  (fpChk 3 ty3 3 = true) ∧
  (allR 0 14 (fun t => tyChk 5 2 10 (ty5 t)) = true) ∧
  (fpChk 5 ty5 14 = true) ∧
  (fpChk 7 ty7 107 = true) ∧
  (allR 0 107 (fun t => cutChk (ty7 t)) = true) ∧
  (allR 0 107 (fun t => edgeChk2 91 92 (ty7 t)) = true) ∧
  (isSymLoopless 7 (TD.sig (ty7 0)) = true) ∧
  (listNodup (TD.auts (ty7 0)) = true) ∧
  (((TD.auts (ty7 0)).all fun c => isPermPack 7 c && isAutPack 7 (TD.sig (ty7 0)) c) = true) ∧
  (t1Inv 7 1 8 (TD.t1 (ty7 0)) = true) ∧
  (isSymLoopless 7 (TD.sig (ty7 38)) = true) ∧
  (listNodup (TD.auts (ty7 38)) = true) ∧
  (((TD.auts (ty7 38)).all fun c => isPermPack 7 c && isAutPack 7 (TD.sig (ty7 38)) c) = true) ∧
  (t1Inv 7 1 8 (TD.t1 (ty7 38)) = true) ∧
  (allR 0 200 (fun i => isSymLoopless 9 (gr i)) = true) ∧
  (allR 200 400 (fun i => isSymLoopless 9 (gr i)) = true) ∧
  (allR 400 600 (fun i => isSymLoopless 9 (gr i)) = true) ∧
  (allR 600 800 (fun i => isSymLoopless 9 (gr i)) = true) ∧
  (allR 800 1000 (fun i => isSymLoopless 9 (gr i)) = true) ∧
  (allR 1000 1200 (fun i => isSymLoopless 9 (gr i)) = true) ∧
  (allR 1200 1400 (fun i => isSymLoopless 9 (gr i)) = true) ∧
  (allR 1400 1600 (fun i => isSymLoopless 9 (gr i)) = true) ∧
  (allR 1600 1800 (fun i => isSymLoopless 9 (gr i)) = true) ∧
  (allR 1800 1897 (fun i => isSymLoopless 9 (gr i)) = true)

private noncomputable def q0 (t v w : Nat) : Bool :=
  checkAutBT (TD.sig (ty7 t)) ((TD.auts (ty7 t)).filter fun c => c % 64 == v + 8 * w) 5 [w, v]
    (removeFirst w (removeFirst v (List.range 7)))

theorem q0_imp (t v w : Nat) (h : q0 t v w = true) :
    checkAutBT (TD.sig (ty7 t)) (TD.auts (ty7 t)) 5 [w, v] (removeFirst w (removeFirst v (List.range 7))) = true :=
  checkAutBT_mono (TD.sig (ty7 t)) _ (TD.auts (ty7 t)) (fun c hc => (List.mem_filter.1 hc).1) 5 _ _ h

def H3 : Prop := q0 0 0 1 = true ∧ q0 0 0 2 = true ∧ q0 0 0 3 = true ∧ q0 0 0 4 = true ∧ q0 0 0 5 = true ∧ q0 0 0 6 = true ∧ q0 0 1 0 = true ∧ q0 0 1 2 = true ∧ q0 0 1 3 = true ∧ q0 0 1 4 = true ∧ q0 0 1 5 = true ∧ q0 0 1 6 = true ∧ q0 0 2 0 = true ∧ q0 0 2 1 = true ∧ q0 0 2 3 = true ∧ q0 0 2 4 = true ∧ q0 0 2 5 = true ∧ q0 0 2 6 = true ∧ q0 0 3 0 = true ∧ q0 0 3 1 = true ∧ q0 0 3 2 = true ∧ q0 0 3 4 = true ∧ q0 0 3 5 = true ∧ q0 0 3 6 = true ∧ q0 0 4 0 = true ∧ q0 0 4 1 = true ∧ q0 0 4 2 = true ∧ q0 0 4 3 = true ∧ q0 0 4 5 = true ∧ q0 0 4 6 = true ∧ q0 0 5 0 = true ∧ q0 0 5 1 = true ∧ q0 0 5 2 = true ∧ q0 0 5 3 = true ∧ q0 0 5 4 = true ∧ q0 0 5 6 = true ∧ q0 0 6 0 = true ∧ q0 0 6 1 = true ∧ q0 0 6 2 = true ∧ q0 0 6 3 = true ∧ q0 0 6 4 = true ∧ q0 0 6 5 = true ∧ q0 38 0 1 = true ∧ q0 38 0 2 = true ∧ q0 38 0 3 = true ∧ q0 38 0 4 = true ∧ q0 38 0 5 = true ∧ q0 38 0 6 = true ∧ q0 38 1 0 = true ∧ q0 38 1 2 = true ∧ q0 38 1 3 = true ∧ q0 38 1 4 = true ∧ q0 38 1 5 = true ∧ q0 38 1 6 = true ∧ q0 38 2 0 = true ∧ q0 38 2 1 = true ∧ q0 38 2 3 = true ∧ q0 38 2 4 = true ∧ q0 38 2 5 = true ∧ q0 38 2 6 = true ∧ q0 38 3 0 = true ∧ q0 38 3 1 = true ∧ q0 38 3 2 = true ∧ q0 38 3 4 = true ∧ q0 38 3 5 = true ∧ q0 38 3 6 = true ∧ q0 38 4 0 = true ∧ q0 38 4 1 = true ∧ q0 38 4 2 = true ∧ q0 38 4 3 = true ∧ q0 38 4 5 = true ∧ q0 38 4 6 = true ∧ q0 38 5 0 = true ∧ q0 38 5 1 = true ∧ q0 38 5 2 = true ∧ q0 38 5 3 = true ∧ q0 38 5 4 = true ∧ q0 38 5 6 = true ∧ q0 38 6 0 = true ∧ q0 38 6 1 = true ∧ q0 38 6 2 = true ∧ q0 38 6 3 = true ∧ q0 38 6 4 = true ∧ q0 38 6 5 = true

def H4 : Prop := allR 1 38 (fun t => tyChk 7 1 8 (ty7 t)) = true ∧ allR 39 107 (fun t => tyChk 7 1 8 (ty7 t)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H3_R3.H4 := by
  intro hcanon htab h3 h4 hpass
  obtain ⟨a_0_0_1, a_0_0_2, a_0_0_3, a_0_0_4, a_0_0_5, a_0_0_6, a_0_1_0, a_0_1_2, a_0_1_3, a_0_1_4, a_0_1_5, a_0_1_6, a_0_2_0, a_0_2_1, a_0_2_3, a_0_2_4, a_0_2_5, a_0_2_6, a_0_3_0, a_0_3_1, a_0_3_2, a_0_3_4, a_0_3_5, a_0_3_6, a_0_4_0, a_0_4_1, a_0_4_2, a_0_4_3, a_0_4_5, a_0_4_6, a_0_5_0, a_0_5_1, a_0_5_2, a_0_5_3, a_0_5_4, a_0_5_6, a_0_6_0, a_0_6_1, a_0_6_2, a_0_6_3, a_0_6_4, a_0_6_5, a_38_0_1, a_38_0_2, a_38_0_3, a_38_0_4, a_38_0_5, a_38_0_6, a_38_1_0, a_38_1_2, a_38_1_3, a_38_1_4, a_38_1_5, a_38_1_6, a_38_2_0, a_38_2_1, a_38_2_3, a_38_2_4, a_38_2_5, a_38_2_6, a_38_3_0, a_38_3_1, a_38_3_2, a_38_3_4, a_38_3_5, a_38_3_6, a_38_4_0, a_38_4_1, a_38_4_2, a_38_4_3, a_38_4_5, a_38_4_6, a_38_5_0, a_38_5_1, a_38_5_2, a_38_5_3, a_38_5_4, a_38_5_6, a_38_6_0, a_38_6_1, a_38_6_2, a_38_6_3, a_38_6_4, a_38_6_5⟩ := h3
  have h0 : checkAutBT (TD.sig (ty7 0)) (TD.auts (ty7 0)) 7 [] (List.range 7) = true :=
    autBT7_of (TD.sig (ty7 0)) (TD.auts (ty7 0)) (q0_imp 0 0 1 a_0_0_1) (q0_imp 0 0 2 a_0_0_2) (q0_imp 0 0 3 a_0_0_3) (q0_imp 0 0 4 a_0_0_4) (q0_imp 0 0 5 a_0_0_5) (q0_imp 0 0 6 a_0_0_6) (q0_imp 0 1 0 a_0_1_0) (q0_imp 0 1 2 a_0_1_2) (q0_imp 0 1 3 a_0_1_3) (q0_imp 0 1 4 a_0_1_4) (q0_imp 0 1 5 a_0_1_5) (q0_imp 0 1 6 a_0_1_6) (q0_imp 0 2 0 a_0_2_0) (q0_imp 0 2 1 a_0_2_1) (q0_imp 0 2 3 a_0_2_3) (q0_imp 0 2 4 a_0_2_4) (q0_imp 0 2 5 a_0_2_5) (q0_imp 0 2 6 a_0_2_6) (q0_imp 0 3 0 a_0_3_0) (q0_imp 0 3 1 a_0_3_1) (q0_imp 0 3 2 a_0_3_2) (q0_imp 0 3 4 a_0_3_4) (q0_imp 0 3 5 a_0_3_5) (q0_imp 0 3 6 a_0_3_6) (q0_imp 0 4 0 a_0_4_0) (q0_imp 0 4 1 a_0_4_1) (q0_imp 0 4 2 a_0_4_2) (q0_imp 0 4 3 a_0_4_3) (q0_imp 0 4 5 a_0_4_5) (q0_imp 0 4 6 a_0_4_6) (q0_imp 0 5 0 a_0_5_0) (q0_imp 0 5 1 a_0_5_1) (q0_imp 0 5 2 a_0_5_2) (q0_imp 0 5 3 a_0_5_3) (q0_imp 0 5 4 a_0_5_4) (q0_imp 0 5 6 a_0_5_6) (q0_imp 0 6 0 a_0_6_0) (q0_imp 0 6 1 a_0_6_1) (q0_imp 0 6 2 a_0_6_2) (q0_imp 0 6 3 a_0_6_3) (q0_imp 0 6 4 a_0_6_4) (q0_imp 0 6 5 a_0_6_5)
  have h38 : checkAutBT (TD.sig (ty7 38)) (TD.auts (ty7 38)) 7 [] (List.range 7) = true :=
    autBT7_of (TD.sig (ty7 38)) (TD.auts (ty7 38)) (q0_imp 38 0 1 a_38_0_1) (q0_imp 38 0 2 a_38_0_2) (q0_imp 38 0 3 a_38_0_3) (q0_imp 38 0 4 a_38_0_4) (q0_imp 38 0 5 a_38_0_5) (q0_imp 38 0 6 a_38_0_6) (q0_imp 38 1 0 a_38_1_0) (q0_imp 38 1 2 a_38_1_2) (q0_imp 38 1 3 a_38_1_3) (q0_imp 38 1 4 a_38_1_4) (q0_imp 38 1 5 a_38_1_5) (q0_imp 38 1 6 a_38_1_6) (q0_imp 38 2 0 a_38_2_0) (q0_imp 38 2 1 a_38_2_1) (q0_imp 38 2 3 a_38_2_3) (q0_imp 38 2 4 a_38_2_4) (q0_imp 38 2 5 a_38_2_5) (q0_imp 38 2 6 a_38_2_6) (q0_imp 38 3 0 a_38_3_0) (q0_imp 38 3 1 a_38_3_1) (q0_imp 38 3 2 a_38_3_2) (q0_imp 38 3 4 a_38_3_4) (q0_imp 38 3 5 a_38_3_5) (q0_imp 38 3 6 a_38_3_6) (q0_imp 38 4 0 a_38_4_0) (q0_imp 38 4 1 a_38_4_1) (q0_imp 38 4 2 a_38_4_2) (q0_imp 38 4 3 a_38_4_3) (q0_imp 38 4 5 a_38_4_5) (q0_imp 38 4 6 a_38_4_6) (q0_imp 38 5 0 a_38_5_0) (q0_imp 38 5 1 a_38_5_1) (q0_imp 38 5 2 a_38_5_2) (q0_imp 38 5 3 a_38_5_3) (q0_imp 38 5 4 a_38_5_4) (q0_imp 38 5 6 a_38_5_6) (q0_imp 38 6 0 a_38_6_0) (q0_imp 38 6 1 a_38_6_1) (q0_imp 38 6 2 a_38_6_2) (q0_imp 38 6 3 a_38_6_3) (q0_imp 38 6 4 a_38_6_4) (q0_imp 38 6 5 a_38_6_5)
  obtain ⟨c1, f1, c3, f3, c5, f5, f7, cc, ce, b0_0, b0_1, b0_2, b0_3, b38_0, b38_1, b38_2, b38_3, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := htab
  have c7 : ∀ t, t < 107 → tyChk 7 1 8 (ty7 t) = true := by
    intro t ht
    by_cases e0 : t = 0
    · subst e0; exact tyChk_of 7 1 8 (ty7 0) b0_0 b0_1 b0_2 h0 b0_3
    by_cases e38 : t = 38
    · subst e38; exact tyChk_of 7 1 8 (ty7 38) b38_0 b38_1 b38_2 h38 b38_3
    by_cases e38 : t < 38
    · exact allR_spec h4.1 t (by omega) e38
    exact allR_spec h4.2 t (by omega) ht
  have tab : TabOK := TabOK_of (fun t ht => allR_spec c1 t (Nat.zero_le _) ht) f1
    (fun t ht => allR_spec c3 t (Nat.zero_le _) ht) f3 (fun t ht => allR_spec c5 t (Nat.zero_le _) ht) f5
    c7 f7 (fun t ht => allR_spec cc t (Nat.zero_le _) ht)
  have hedge : EdgeOK 91 92 := EdgeOK_of (fun t ht => allR_spec ce t (Nat.zero_le _) ht)
  have hsym : ∀ i, i < 1897 → isSymLoopless 9 (gr i) = true := by
    intro i hi
    by_cases q0 : i < 200
    · exact allR_spec s0 i (by omega) q0
    by_cases q1 : i < 400
    · exact allR_spec s1 i (by omega) q1
    by_cases q2 : i < 600
    · exact allR_spec s2 i (by omega) q2
    by_cases q3 : i < 800
    · exact allR_spec s3 i (by omega) q3
    by_cases q4 : i < 1000
    · exact allR_spec s4 i (by omega) q4
    by_cases q5 : i < 1200
    · exact allR_spec s5 i (by omega) q5
    by_cases q6 : i < 1400
    · exact allR_spec s6 i (by omega) q6
    by_cases q7 : i < 1600
    · exact allR_spec s7 i (by omega) q7
    by_cases q8 : i < 1800
    · exact allR_spec s8 i (by omega) q8
    exact allR_spec s9 i (by omega) hi
  have hneg := neg_of_canon tab gr 1897 hcanon hsym hpass
  intro G _ hG _ _ hlo _ _ _
  by_contra hno
  push Not at hno
  have hv := vol25_eq G
  have hbad : ∀ c : Fin 25 → Bool, 52 ≤ bad25 G c := fun c => by
    have h1 := hno (Finset.univ.filter fun v => c v = true)
    have h2 := bad25_eq G (Finset.univ.filter fun v => c v = true)
    have h3 : (fun v => decide (v ∈ Finset.univ.filter fun v => c v = true)) = c := by
      funext v; simp
    rw [h3] at h2
    omega
  exact final_contra tab 91 92 hedge hneg G hG (by omega) (by omega) hbad

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H3_R3_H4_R1
