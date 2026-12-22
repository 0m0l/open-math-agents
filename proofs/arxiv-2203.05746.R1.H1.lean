-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2203_05746_R1

namespace OMA.P_arxiv_2203_05746_R1_H1

open OMA.S_arxiv_2203_05746

private lemma asdimLe_mono {B : Type} {M : CoxeterMatrix B} {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) (h : AsdimLe M m₁) : AsdimLe M m₂ := by
  intro R
  obtain ⟨D, cover, hcov, hdiam, hmult⟩ := h R
  refine ⟨D, cover, hcov, hdiam, fun x => ?_⟩
  calc
    {U | U ∈ cover ∧ ∃ y ∈ U, Within M R x y}.encard ≤ (m₁ : ENat) + 1 := hmult x
    _ ≤ (m₂ : ENat) + 1 := add_le_add (Nat.cast_le.mpr hle) le_rfl

private lemma one_le_cliqueNum {n : ℕ} (M : CoxeterMatrix (Fin n)) (hn : 1 ≤ n) :
    1 ≤ (definingGraph M).cliqueNum := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hcl : (definingGraph M).IsClique ({i₀} : Finset (Fin n)) := by
    simp [SimpleGraph.isClique_iff]
  simpa using hcl.card_le_cliqueNum

private lemma rank_le_cliqueNum_of_eq_two {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h2 : ∀ i j : Fin n, i ≠ j → M i j = 2) :
    n ≤ (definingGraph M).cliqueNum := by
  have hcl : (definingGraph M).IsClique (Finset.univ : Finset (Fin n)) := by
    intro i _ j _ hij
    rw [definingGraph, SimpleGraph.fromRel_adj]
    exact ⟨hij, Or.inl (by rw [h2 i j hij]; decide)⟩
  simpa using hcl.card_le_cliqueNum

/-! ### Part 1: Free Artin groups (all off-diagonal entries equal to 0) -/

private def toFree {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h0 : ∀ i j : Fin n, i ≠ j → M i j = 0) :
    ArtinGroup M →* FreeGroup (Fin n) :=
  PresentedGroup.toGroup (f := FreeGroup.of) fun _ hr => by
    rcases hr with ⟨i, j, hij, hne, _⟩
    exact absurd (h0 i j hij) hne

private lemma ofFree_toFree {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h0 : ∀ i j : Fin n, i ≠ j → M i j = 0) (x : ArtinGroup M) :
    PresentedGroup.mk (artinRelations M) (toFree M h0 x) = x := by
  have hcomp :
      (PresentedGroup.mk (artinRelations M)).comp (toFree M h0) = MonoidHom.id (ArtinGroup M) := by
    apply PresentedGroup.ext
    intro i
    change PresentedGroup.mk (artinRelations M) (toFree M h0 (PresentedGroup.of i)) =
      PresentedGroup.of i
    rw [toFree, PresentedGroup.toGroup.of]
    rfl
  exact congrArg (fun f => f x) hcomp

private lemma toFree_injective {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h0 : ∀ i j : Fin n, i ≠ j → M i j = 0) :
    Function.Injective (toFree M h0) := by
  intro x y hxy
  rw [← ofFree_toFree M h0 x, ← ofFree_toFree M h0 y, hxy]

private lemma toFree_signedGenerator {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h0 : ∀ i j : Fin n, i ≠ j → M i j = 0) (b : Fin n × Bool) :
    toFree M h0 (signedGenerator M b) = FreeGroup.mk [b] := by
  rcases b with ⟨i, b⟩
  cases b
  · simp [signedGenerator, toFree, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  · simp [signedGenerator, toFree, FreeGroup.of]

private lemma toFree_wordProd {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h0 : ∀ i j : Fin n, i ≠ j → M i j = 0) (word : List (Fin n × Bool)) :
    toFree M h0 (word.map (signedGenerator M)).prod = FreeGroup.mk word := by
  induction word with
  | nil =>
    simp [FreeGroup.one_eq_mk]
  | cons b tl ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, toFree_signedGenerator, ih]
    rw [FreeGroup.mul_mk, List.singleton_append]

private lemma within_iff_freeNorm_le {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h0 : ∀ i j : Fin n, i ≠ j → M i j = 0) (R : ℕ) (x y : ArtinGroup M) :
    Within M R x y ↔ FreeGroup.norm ((toFree M h0 x)⁻¹ * toFree M h0 y) ≤ R := by
  constructor
  · rintro ⟨word, hlen, hprod⟩
    have hmk : FreeGroup.mk word = (toFree M h0 x)⁻¹ * toFree M h0 y := by
      rw [← toFree_wordProd M h0 word, hprod, map_mul, map_inv]
    rw [← hmk]
    exact FreeGroup.norm_mk_le.trans hlen
  · intro hle
    refine ⟨((toFree M h0 x)⁻¹ * toFree M h0 y).toWord, hle, ?_⟩
    apply toFree_injective M h0
    rw [toFree_wordProd, FreeGroup.mk_toWord, map_mul, map_inv]

private lemma reduce_append_singleton_prefix {α : Type*} [DecidableEq α]
    (w : List (α × Bool)) (hw : FreeGroup.IsReduced w) (s : α × Bool) :
    (FreeGroup.reduce (w ++ [s])).take (w.length - 1) = w.take (w.length - 1) ∧
    w.length - 1 ≤ (FreeGroup.reduce (w ++ [s])).length := by
  rcases List.eq_nil_or_concat w with rfl | ⟨u, a, rfl⟩
  · simp
  · rw [List.concat_eq_append] at hw ⊢
    have hu : FreeGroup.IsReduced u :=
      FreeGroup.isReduced_iff_not_step.mpr fun _ hstep => hw.not_step hstep.append_right
    by_cases hcancel : a.1 = s.1 ∧ a.2 = !s.2
    · have hstep : FreeGroup.Red.Step (u ++ [a] ++ [s]) u := by
        rcases a with ⟨a1, a2⟩
        rcases s with ⟨s1, s2⟩
        dsimp at hcancel
        rcases hcancel with ⟨rfl, rfl⟩
        simpa [List.append_assoc] using
          (FreeGroup.Red.Step.not_rev (L₁ := u) (L₂ := []) (x := a1) (b := s2))
      have hred : FreeGroup.reduce (u ++ [a] ++ [s]) = u := by
        rw [FreeGroup.reduce.Step.eq hstep, hu.reduce_eq]
      rw [hred]
      have hlen : (u ++ [a]).length - 1 = u.length := by simp
      rw [hlen]
      simp
    · have hred_as : FreeGroup.IsReduced ([a] ++ [s]) := by
        rw [List.singleton_append, FreeGroup.isReduced_cons_cons]
        refine ⟨?_, FreeGroup.IsReduced.singleton⟩
        intro h1
        by_contra h2
        apply hcancel
        refine ⟨h1, ?_⟩
        cases ha : a.2 <;> cases hs : s.2 <;> simp_all
      have hred_all : FreeGroup.IsReduced (u ++ [a] ++ [s]) :=
        hw.append_overlap hred_as (List.cons_ne_nil a [])
      rw [hred_all.reduce_eq]
      have hlen : (u ++ [a]).length - 1 = u.length := by simp
      rw [hlen]
      simp [List.append_assoc]

private lemma reduce_append_prefix {α : Type*} [DecidableEq α]
    (L : List (α × Bool)) :
    ∀ (w : List (α × Bool)), FreeGroup.IsReduced w →
      (FreeGroup.reduce (w ++ L)).take (w.length - L.length) = w.take (w.length - L.length) ∧
      w.length - L.length ≤ (FreeGroup.reduce (w ++ L)).length := by
  induction L with
  | nil =>
    intro w hw
    simp [hw.reduce_eq]
  | cons s tl ih =>
    intro w hw
    have hstep := reduce_append_singleton_prefix w hw s
    set w₁ := FreeGroup.reduce (w ++ [s])
    have hw₁ : FreeGroup.IsReduced w₁ :=
      FreeGroup.isReduced_iff_reduce_eq.mpr FreeGroup.reduce.idem
    have hih := ih w₁ hw₁
    have hred_eq : FreeGroup.reduce (w ++ s :: tl) = FreeGroup.reduce (w₁ ++ tl) := by
      have happ : w ++ s :: tl = (w ++ [s]) ++ tl := by simp
      rw [happ, ← FreeGroup.reduce_append_reduce_reduce,
        ← FreeGroup.reduce_append_reduce_reduce (L₁ := w₁) (L₂ := tl), FreeGroup.reduce.idem]
    rw [hred_eq]
    have hk1 : w.length - (s :: tl).length ≤ w₁.length - tl.length := by
      simp only [List.length_cons]
      omega
    have hk2 : w.length - (s :: tl).length ≤ w.length - 1 := by
      simp only [List.length_cons]
      omega
    refine ⟨?_, hk1.trans hih.2⟩
    calc
      (FreeGroup.reduce (w₁ ++ tl)).take (w.length - (s :: tl).length)
        = ((FreeGroup.reduce (w₁ ++ tl)).take (w₁.length - tl.length)).take
            (w.length - (s :: tl).length) := by
            rw [List.take_take, Nat.min_eq_left hk1]
      _ = (w₁.take (w₁.length - tl.length)).take (w.length - (s :: tl).length) := by
            rw [hih.1]
      _ = w₁.take (w.length - (s :: tl).length) := by
            rw [List.take_take, Nat.min_eq_left hk1]
      _ = (w₁.take (w.length - 1)).take (w.length - (s :: tl).length) := by
            rw [List.take_take, Nat.min_eq_left hk2]
      _ = (w.take (w.length - 1)).take (w.length - (s :: tl).length) := by
            rw [hstep.1]
      _ = w.take (w.length - (s :: tl).length) := by
            rw [List.take_take, Nat.min_eq_left hk2]

private lemma toWord_take_eq_of_norm_le {α : Type*} [DecidableEq α]
    (x z : FreeGroup α) (p R : ℕ)
    (hdist : FreeGroup.norm (z⁻¹ * x) ≤ R)
    (hlen : p + R ≤ x.toWord.length) :
    x.toWord.take p = z.toWord.take p := by
  have hLlen : (x⁻¹ * z).toWord.length ≤ R := by
    have hnorm : (x⁻¹ * z).toWord.length = FreeGroup.norm (x⁻¹ * z) := rfl
    rw [hnorm, show x⁻¹ * z = (z⁻¹ * x)⁻¹ by group, FreeGroup.norm_inv_eq]
    exact hdist
  have hmul : FreeGroup.reduce (x.toWord ++ (x⁻¹ * z).toWord) = z.toWord := by
    rw [← FreeGroup.toWord_mul, mul_inv_cancel_left]
  have hpref := (reduce_append_prefix (x⁻¹ * z).toWord x.toWord FreeGroup.isReduced_toWord).1
  rw [hmul] at hpref
  have hp : p ≤ x.toWord.length - (x⁻¹ * z).toWord.length := by omega
  calc
    x.toWord.take p = (x.toWord.take (x.toWord.length - (x⁻¹ * z).toWord.length)).take p := by
      rw [List.take_take, Nat.min_eq_left hp]
    _ = (z.toWord.take (x.toWord.length - (x⁻¹ * z).toWord.length)).take p := by
      rw [← hpref]
    _ = z.toWord.take p := by
      rw [List.take_take, Nat.min_eq_left hp]

private lemma asdimLe_free {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h0 : ∀ i j : Fin n, i ≠ j → M i j = 0) :
    AsdimLe M 1 := by
  intro R
  let S : ℕ := 2 * R + 1
  have hSpos : 0 < S := by omega
  let shell : FreeGroup (Fin n) → ℕ := fun g => g.toWord.length / S
  let prefLen : ℕ → ℕ := fun m => m * S - R
  let key : FreeGroup (Fin n) → ℕ × List (Fin n × Bool) :=
    fun g => (shell g, g.toWord.take (prefLen (shell g)))
  let cell : ℕ × List (Fin n × Bool) → Set (ArtinGroup M) :=
    fun k => {x | key (toFree M h0 x) = k}
  let cover : Set (Set (ArtinGroup M)) := Set.range cell
  refine ⟨2 * (S + R), cover, ?_, ?_, ?_⟩
  · intro x
    exact ⟨cell (key (toFree M h0 x)), ⟨key (toFree M h0 x), rfl⟩, rfl⟩
  · rintro U ⟨k, rfl⟩ x hx y hy
    rw [within_iff_freeNorm_le M h0]
    set gx := toFree M h0 x
    set gy := toFree M h0 y
    have hkey : key gx = key gy := hx.trans hy.symm
    have hsh : shell gx = shell gy := congrArg Prod.fst hkey
    have hpref : gx.toWord.take (prefLen (shell gx)) = gy.toWord.take (prefLen (shell gx)) := by
      have h2 := congrArg Prod.snd hkey
      dsimp only [key] at h2
      rw [← hsh] at h2
      exact h2
    set p := prefLen (shell gx)
    have hgx : gx = FreeGroup.mk (gx.toWord.take p) * FreeGroup.mk (gx.toWord.drop p) := by
      rw [FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
    have hgy : gy = FreeGroup.mk (gy.toWord.take p) * FreeGroup.mk (gy.toWord.drop p) := by
      rw [FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
    have hprod : gx⁻¹ * gy =
        (FreeGroup.mk (gx.toWord.drop p))⁻¹ * FreeGroup.mk (gy.toWord.drop p) := by
      nth_rw 1 [hgx, hgy]
      rw [hpref, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    have hdrop_le : ∀ g : FreeGroup (Fin n), shell g = shell gx →
        (g.toWord.drop p).length ≤ S + R := by
      intro g hg
      rw [List.length_drop]
      have hlt : g.toWord.length < (shell gx + 1) * S := by
        have h1 := Nat.lt_mul_div_succ g.toWord.length hSpos
        rw [Nat.mul_comm] at h1
        simpa [shell, hg] using h1
      have hm : shell gx = 0 ∨ 1 ≤ shell gx := by omega
      rcases hm with hm0 | hm1
      · simp only [p, prefLen, hm0, Nat.zero_mul, Nat.zero_sub, Nat.sub_zero]
        simp only [hm0, Nat.zero_add, Nat.one_mul] at hlt
        omega
      · have hRS : R ≤ shell gx * S := by
          have h1 : 1 * S ≤ shell gx * S := Nat.mul_le_mul_right S hm1
          omega
        simp only [p, prefLen]
        have hlt' : g.toWord.length < shell gx * S + S := by
          simpa [Nat.add_mul] using hlt
        omega
    calc
      FreeGroup.norm (gx⁻¹ * gy)
        = FreeGroup.norm ((FreeGroup.mk (gx.toWord.drop p))⁻¹ *
            FreeGroup.mk (gy.toWord.drop p)) := by rw [hprod]
      _ ≤ FreeGroup.norm (FreeGroup.mk (gx.toWord.drop p))⁻¹ +
            FreeGroup.norm (FreeGroup.mk (gy.toWord.drop p)) := FreeGroup.norm_mul_le _ _
      _ = FreeGroup.norm (FreeGroup.mk (gx.toWord.drop p)) +
            FreeGroup.norm (FreeGroup.mk (gy.toWord.drop p)) := by rw [FreeGroup.norm_inv_eq]
      _ ≤ (gx.toWord.drop p).length + (gy.toWord.drop p).length :=
            Nat.add_le_add FreeGroup.norm_mk_le FreeGroup.norm_mk_le
      _ ≤ (S + R) + (S + R) := Nat.add_le_add (hdrop_le gx rfl) (hdrop_le gy hsh.symm)
      _ = 2 * (S + R) := by omega
  · intro z
    classical
    let hit : Set (Set (ArtinGroup M)) := {U | U ∈ cover ∧ ∃ y ∈ U, Within M R z y}
    let color : Set (ArtinGroup M) → Fin 2 := fun U =>
      if h : ∃ y ∈ U, Within M R z y then
        ⟨shell (toFree M h0 h.choose) % 2, Nat.mod_lt _ (by decide)⟩
      else 0
    have hinj : Set.InjOn color hit := by
      intro U₁ hU₁ U₂ hU₂ hcol
      rcases hU₁ with ⟨⟨k₁, rfl⟩, hex₁⟩
      rcases hU₂ with ⟨⟨k₂, rfl⟩, hex₂⟩
      dsimp only [color] at hcol
      rw [dif_pos hex₁, dif_pos hex₂] at hcol
      have hpar : shell (toFree M h0 hex₁.choose) % 2 = shell (toFree M h0 hex₂.choose) % 2 :=
        congrArg Fin.val hcol
      set y₁ := hex₁.choose
      set y₂ := hex₂.choose
      have hy₁U : key (toFree M h0 y₁) = k₁ := hex₁.choose_spec.1
      have hy₂U : key (toFree M h0 y₂) = k₂ := hex₂.choose_spec.1
      have hd₁ : FreeGroup.norm ((toFree M h0 z)⁻¹ * toFree M h0 y₁) ≤ R :=
        (within_iff_freeNorm_le M h0 R z y₁).mp hex₁.choose_spec.2
      have hd₂ : FreeGroup.norm ((toFree M h0 z)⁻¹ * toFree M h0 y₂) ≤ R :=
        (within_iff_freeNorm_le M h0 R z y₂).mp hex₂.choose_spec.2
      set g₁ := toFree M h0 y₁
      set g₂ := toFree M h0 y₂
      set gz := toFree M h0 z
      have hdist12 : FreeGroup.norm (g₁⁻¹ * g₂) ≤ 2 * R := by
        have hrew : g₁⁻¹ * g₂ = (gz⁻¹ * g₁)⁻¹ * (gz⁻¹ * g₂) := by group
        rw [hrew]
        calc
          FreeGroup.norm ((gz⁻¹ * g₁)⁻¹ * (gz⁻¹ * g₂))
            ≤ FreeGroup.norm (gz⁻¹ * g₁)⁻¹ + FreeGroup.norm (gz⁻¹ * g₂) :=
              FreeGroup.norm_mul_le _ _
          _ = FreeGroup.norm (gz⁻¹ * g₁) + FreeGroup.norm (gz⁻¹ * g₂) := by
              rw [FreeGroup.norm_inv_eq]
          _ ≤ R + R := Nat.add_le_add hd₁ hd₂
          _ = 2 * R := by omega
      have hlen_le12 : g₂.toWord.length ≤ g₁.toWord.length + 2 * R := by
        have hmul : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
        have hle : FreeGroup.norm g₂ ≤ FreeGroup.norm g₁ + FreeGroup.norm (g₁⁻¹ * g₂) := by
          nth_rw 1 [hmul]
          exact FreeGroup.norm_mul_le _ _
        have : g₂.toWord.length ≤ g₁.toWord.length + FreeGroup.norm (g₁⁻¹ * g₂) := hle
        omega
      have hlen_le21 : g₁.toWord.length ≤ g₂.toWord.length + 2 * R := by
        have hmul : g₁ = g₂ * (g₁⁻¹ * g₂)⁻¹ := by group
        have hle : FreeGroup.norm g₁ ≤ FreeGroup.norm g₂ + FreeGroup.norm (g₁⁻¹ * g₂)⁻¹ := by
          nth_rw 1 [hmul]
          exact FreeGroup.norm_mul_le _ _
        rw [FreeGroup.norm_inv_eq] at hle
        have : g₁.toWord.length ≤ g₂.toWord.length + FreeGroup.norm (g₁⁻¹ * g₂) := hle
        omega
      have hsh1_lo : shell g₁ * S ≤ g₁.toWord.length := by
        simpa [shell, Nat.mul_comm] using Nat.mul_div_le g₁.toWord.length S
      have hsh1_hi : g₁.toWord.length < (shell g₁ + 1) * S := by
        simpa [shell, Nat.mul_comm] using Nat.lt_mul_div_succ g₁.toWord.length hSpos
      have hsh2_lo : shell g₂ * S ≤ g₂.toWord.length := by
        simpa [shell, Nat.mul_comm] using Nat.mul_div_le g₂.toWord.length S
      have hsh2_hi : g₂.toWord.length < (shell g₂ + 1) * S := by
        simpa [shell, Nat.mul_comm] using Nat.lt_mul_div_succ g₂.toWord.length hSpos
      have hsh_eq : shell g₁ = shell g₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hgap : shell g₁ + 2 ≤ shell g₂ := by omega
          have hmul : (shell g₁ + 2) * S ≤ shell g₂ * S := Nat.mul_le_mul_right S hgap
          have hstep : (shell g₁ + 2) * S = (shell g₁ + 1) * S + S := by ring
          omega
        · have hgap : shell g₂ + 2 ≤ shell g₁ := by omega
          have hmul : (shell g₂ + 2) * S ≤ shell g₁ * S := Nat.mul_le_mul_right S hgap
          have hstep : (shell g₂ + 2) * S = (shell g₂ + 1) * S + S := by ring
          omega
      have hpref_eq : g₁.toWord.take (prefLen (shell g₁)) = g₂.toWord.take (prefLen (shell g₂)) := by
        rw [← hsh_eq]
        rcases Nat.eq_zero_or_pos (shell g₁) with hm0 | hmpos
        · simp [prefLen, hm0]
        · have hRS : R ≤ shell g₁ * S := by
            have h1 : 1 * S ≤ shell g₁ * S := Nat.mul_le_mul_right S hmpos
            omega
          have hlen1 : prefLen (shell g₁) + R ≤ g₁.toWord.length := by
            simp only [prefLen]
            omega
          have hlen2 : prefLen (shell g₁) + R ≤ g₂.toWord.length := by
            simp only [prefLen]
            rw [hsh_eq] at hRS ⊢
            omega
          rw [toWord_take_eq_of_norm_le g₁ gz (prefLen (shell g₁)) R hd₁ hlen1,
              toWord_take_eq_of_norm_le g₂ gz (prefLen (shell g₁)) R hd₂ hlen2]
      have hk_eq : k₁ = k₂ := by
        rw [← hy₁U, ← hy₂U]
        exact Prod.ext hsh_eq hpref_eq
      rw [hk_eq]
    calc
      hit.encard ≤ (Set.univ : Set (Fin 2)).encard :=
        Set.encard_le_encard_of_injOn (fun _ _ => Set.mem_univ _) hinj
      _ = (1 : ENat) + 1 := by
        simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]
        norm_num

/-! ### Part 2: Free abelian Artin groups (all off-diagonal entries equal to 2) -/

private lemma braidProduct_of_eq_two {n : ℕ} (M : CoxeterMatrix (Fin n))
    {i j : Fin n} (hij : M i j = 2) :
    braidProduct M i j = FreeGroup.of i * FreeGroup.of j := by
  simp [braidProduct, CoxeterSystem.braidWord, hij, CoxeterSystem.alternatingWord]

private def toAb {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h2 : ∀ i j : Fin n, i ≠ j → M i j = 2) :
    ArtinGroup M →* Multiplicative (Fin n → ℤ) :=
  PresentedGroup.toGroup
    (f := fun i : Fin n => Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
    fun _ hr => by
      rcases hr with ⟨i, j, hij, _, rfl⟩
      rw [braidProduct_of_eq_two M (h2 i j hij),
          braidProduct_of_eq_two M (h2 j i hij.symm),
          map_mul, map_inv, map_mul, map_mul,
          mul_comm ((FreeGroup.lift _) (FreeGroup.of j)), mul_inv_cancel]

private lemma comm_of_comm_gens {n : ℕ} (M : CoxeterMatrix (Fin n))
    (g : ArtinGroup M)
    (hg : ∀ j : Fin n, g * PresentedGroup.of j = PresentedGroup.of j * g) :
    ∀ x : ArtinGroup M, g * x = x * g := by
  let C : Subgroup (ArtinGroup M) :=
    { carrier := {x | g * x = x * g}
      mul_mem' := by
        intro x y hx hy
        change g * (x * y) = (x * y) * g
        calc
          g * (x * y) = (g * x) * y := (mul_assoc _ _ _).symm
          _ = (x * g) * y := by rw [hx]
          _ = x * (g * y) := mul_assoc _ _ _
          _ = x * (y * g) := by rw [hy]
          _ = (x * y) * g := (mul_assoc _ _ _).symm
      one_mem' := by simp
      inv_mem' := by
        intro x hx
        change g * x⁻¹ = x⁻¹ * g
        have h1 : x * (g * x⁻¹) = x * (x⁻¹ * g) := by
          calc
            x * (g * x⁻¹) = (x * g) * x⁻¹ := (mul_assoc _ _ _).symm
            _ = (g * x) * x⁻¹ := by rw [← hx]
            _ = g := mul_inv_cancel_right _ _
            _ = x * (x⁻¹ * g) := (mul_inv_cancel_left _ _).symm
        exact mul_left_cancel h1 }
  exact fun x => PresentedGroup.generated_by (artinRelations M) C hg x

private lemma artinGroup_comm {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h2 : ∀ i j : Fin n, i ≠ j → M i j = 2) :
    ∀ a b : ArtinGroup M, a * b = b * a := by
  have hgen : ∀ i j : Fin n,
      (PresentedGroup.of i : ArtinGroup M) * PresentedGroup.of j =
        PresentedGroup.of j * PresentedGroup.of i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hmem : braidProduct M i j * (braidProduct M j i)⁻¹ ∈ artinRelations M :=
        ⟨i, j, hij, by rw [h2 i j hij]; decide, rfl⟩
      have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
      rw [braidProduct_of_eq_two M (h2 i j hij),
          braidProduct_of_eq_two M (h2 j i (Ne.symm hij)),
          map_mul, map_mul] at heq
      exact heq
  have hgen_all : ∀ (i : Fin n) (b : ArtinGroup M),
      (PresentedGroup.of i : ArtinGroup M) * b = b * PresentedGroup.of i :=
    fun i => comm_of_comm_gens M (PresentedGroup.of i) (hgen i)
  intro a b
  exact (comm_of_comm_gens M b (fun i => (hgen_all i b).symm) a).symm

private def coord {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h2 : ∀ i j : Fin n, i ≠ j → M i j = 2) (x : ArtinGroup M) : Fin n → ℤ :=
  Multiplicative.toAdd (toAb M h2 x)

private lemma coord_injective {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h2 : ∀ i j : Fin n, i ≠ j → M i j = 2) :
    Function.Injective (coord M h2) := by
  let : CommGroup (ArtinGroup M) :=
    { (inferInstance : Group (ArtinGroup M)) with mul_comm := artinGroup_comm M h2 }
  let ofAb : Multiplicative (Fin n → ℤ) →* ArtinGroup M :=
    { toFun := fun v =>
        ∏ i : Fin n, (PresentedGroup.of i : ArtinGroup M) ^ (Multiplicative.toAdd v i)
      map_one' := by simp
      map_mul' := fun u v => by
        simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }
  have hcomp : ofAb.comp (toAb M h2) = MonoidHom.id (ArtinGroup M) := by
    apply PresentedGroup.ext
    intro j
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toAb, PresentedGroup.toGroup.of,
      ofAb, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro h
      exact absurd (Finset.mem_univ j) h
  intro x y hxy
  have htab : toAb M h2 x = toAb M h2 y := Multiplicative.toAdd.injective hxy
  have hx : ofAb (toAb M h2 x) = x := congrArg (fun f => f x) hcomp
  have hy : ofAb (toAb M h2 y) = y := congrArg (fun f => f y) hcomp
  rw [← hx, ← hy, htab]

private lemma coord_one {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h2 : ∀ i j : Fin n, i ≠ j → M i j = 2) :
    coord M h2 1 = 0 := by
  simp [coord]

private lemma coord_mul {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h2 : ∀ i j : Fin n, i ≠ j → M i j = 2) (x y : ArtinGroup M) :
    coord M h2 (x * y) = coord M h2 x + coord M h2 y := by
  simp [coord, map_mul]

private lemma coord_inv {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h2 : ∀ i j : Fin n, i ≠ j → M i j = 2) (x : ArtinGroup M) :
    coord M h2 x⁻¹ = -coord M h2 x := by
  simp [coord, map_inv]

private lemma coord_inv_mul {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h2 : ∀ i j : Fin n, i ≠ j → M i j = 2) (x y : ArtinGroup M) :
    coord M h2 (x⁻¹ * y) = coord M h2 y - coord M h2 x := by
  rw [coord_mul, coord_inv, neg_add_eq_sub]

private lemma coord_pow {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h2 : ∀ i j : Fin n, i ≠ j → M i j = 2) (x : ArtinGroup M) (k : ℕ) :
    coord M h2 (x ^ k) = k • coord M h2 x := by
  induction k with
  | zero => simp [coord_one]
  | succ k ih =>
    rw [pow_succ, coord_mul, ih, succ_nsmul]

private lemma coord_signedGenerator {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h2 : ∀ i j : Fin n, i ≠ j → M i j = 2) (b : Fin n × Bool) :
    coord M h2 (signedGenerator M b) =
      if b.2 then Pi.single b.1 (1 : ℤ) else -Pi.single b.1 (1 : ℤ) := by
  rcases b with ⟨i, b⟩
  cases b <;> simp [signedGenerator, coord, toAb]

private def l1Norm {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (v i).natAbs

private lemma l1Norm_add_le {n : ℕ} (u v : Fin n → ℤ) :
    l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le (u i) (v i)

private lemma l1Norm_neg {n : ℕ} (v : Fin n → ℤ) :
    l1Norm (-v) = l1Norm v := by
  simp [l1Norm]

private lemma l1Norm_single_one {n : ℕ} (i : Fin n) :
    l1Norm (Pi.single i (1 : ℤ)) = 1 := by
  unfold l1Norm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro h
    exact absurd (Finset.mem_univ i) h

private lemma within_iff_l1Norm_le {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h2 : ∀ i j : Fin n, i ≠ j → M i j = 2) (R : ℕ) (x y : ArtinGroup M) :
    Within M R x y ↔ l1Norm (coord M h2 y - coord M h2 x) ≤ R := by
  constructor
  · rintro ⟨word, hlen, hprod⟩
    have hword : ∀ w : List (Fin n × Bool),
        l1Norm (coord M h2 (w.map (signedGenerator M)).prod) ≤ w.length := by
      intro w
      induction w with
      | nil => simp [l1Norm, coord_one]
      | cons b tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, coord_mul]
        have hb : l1Norm (coord M h2 (signedGenerator M b)) = 1 := by
          rw [coord_signedGenerator]
          cases b.2
          · simp [l1Norm_neg, l1Norm_single_one]
          · simp [l1Norm_single_one]
        calc
          l1Norm (coord M h2 (signedGenerator M b) +
              coord M h2 (tl.map (signedGenerator M)).prod)
            ≤ l1Norm (coord M h2 (signedGenerator M b)) +
                l1Norm (coord M h2 (tl.map (signedGenerator M)).prod) := l1Norm_add_le _ _
          _ ≤ 1 + tl.length := by rw [hb]; exact Nat.add_le_add_left ih 1
          _ = tl.length + 1 := Nat.add_comm 1 tl.length
    have h1 := hword word
    rw [hprod, coord_inv_mul] at h1
    exact h1.trans hlen
  · intro hle
    let v : Fin n → ℤ := coord M h2 y - coord M h2 x
    let seg : Fin n → List (Fin n × Bool) :=
      fun i => List.replicate (v i).natAbs (i, decide (0 ≤ v i))
    let word : List (Fin n × Bool) := ((List.finRange n).map seg).flatten
    have hword_len : word.length = l1Norm v := by
      dsimp only [word, seg, l1Norm]
      rw [List.length_flatten, List.map_map, Fin.sum_univ_def]
      congr 1
      apply List.map_congr_left
      intro i _
      simp
    have hseg_coord : ∀ i : Fin n,
        coord M h2 ((seg i).map (signedGenerator M)).prod = Pi.single i (v i) := by
      intro i
      dsimp only [seg]
      rw [List.map_replicate, List.prod_replicate, coord_pow, coord_signedGenerator]
      ext j
      by_cases hvi : 0 ≤ v i
      · simp only [decide_eq_true hvi, ↓reduceIte, Pi.smul_apply, nsmul_eq_mul]
        by_cases hji : j = i
        · subst hji
          simp [Int.natAbs_of_nonneg hvi]
        · simp [Pi.single_eq_of_ne hji]
      · simp only [decide_eq_false hvi, Bool.false_eq_true, ↓reduceIte, Pi.smul_apply,
          Pi.neg_apply, nsmul_eq_mul]
        by_cases hji : j = i
        · subst hji
          have hle0 : v j ≤ 0 := le_of_not_ge hvi
          simp [Int.ofNat_natAbs_of_nonpos hle0]
        · simp [Pi.single_eq_of_ne hji]
    refine ⟨word, hword_len ▸ hle, ?_⟩
    apply coord_injective M h2
    rw [coord_inv_mul]
    have hflat : ∀ ls : List (List (Fin n × Bool)),
        coord M h2 (ls.flatten.map (signedGenerator M)).prod =
          (ls.map fun l => coord M h2 (l.map (signedGenerator M)).prod).sum := by
      intro ls
      induction ls with
      | nil => simp [coord_one]
      | cons l rest ih =>
        simp only [List.flatten_cons, List.map_append, List.prod_append, coord_mul, ih,
          List.map_cons, List.sum_cons]
    dsimp only [word]
    rw [hflat, List.map_map]
    have hsum :
        ((List.finRange n).map ((fun l => coord M h2 (l.map (signedGenerator M)).prod) ∘ seg)).sum =
          ∑ i : Fin n, Pi.single i (v i) := by
      rw [Fin.sum_univ_def]
      congr 1
      apply List.map_congr_left
      intro i _
      exact hseg_coord i
    rw [hsum]
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [v]
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h
      exact absurd (Finset.mem_univ j) h

private lemma asdimLe_abelian {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h2 : ∀ i j : Fin n, i ≠ j → M i j = 2) :
    AsdimLe M n := by
  intro R
  let W : ℤ := 2 * (R : ℤ) + 1
  let P : ℤ := ((n : ℤ) + 1) * W
  have hWpos : 0 < W := by omega
  have hPpos : 0 < P := by
    have : 1 ≤ (n : ℤ) + 1 := by omega
    nlinarith
  let inCell : Fin (n + 1) → (Fin n → ℤ) → (Fin n → ℤ) → Prop :=
    fun c q v =>
      ∀ i : Fin n,
        q i * P + (c.val : ℤ) * W + 2 * (R : ℤ) ≤ v i ∧
        v i < (q i + 1) * P + (c.val : ℤ) * W
  let cell : Fin (n + 1) × (Fin n → ℤ) → Set (ArtinGroup M) :=
    fun p => {x | inCell p.1 p.2 (coord M h2 x)}
  let cover : Set (Set (ArtinGroup M)) := Set.range cell
  refine ⟨n * ((n + 1) * (2 * R + 1)), cover, ?_, ?_, ?_⟩
  · intro x
    let v : Fin n → ℤ := coord M h2 x
    have hslot : ∀ i : Fin n, ((v i % P) / W).toNat < n + 1 := by
      intro i
      have hr0 : 0 ≤ v i % P := Int.emod_nonneg (v i) (ne_of_gt hPpos)
      have hr1 : v i % P < P := Int.emod_lt_of_pos (v i) hPpos
      have hdiv := Int.mul_ediv_add_emod (v i % P) W
      have hm0 : 0 ≤ (v i % P) % W := Int.emod_nonneg _ (ne_of_gt hWpos)
      have hm1 : (v i % P) % W < W := Int.emod_lt_of_pos _ hWpos
      have hq0 : 0 ≤ (v i % P) / W := by nlinarith
      have hq1 : (v i % P) / W < (n : ℤ) + 1 := by nlinarith
      omega
    let slot : Fin n → Fin (n + 1) := fun i => ⟨((v i % P) / W).toNat, hslot i⟩
    have hnot_univ : (Finset.univ.image slot).card < (Finset.univ : Finset (Fin (n + 1))).card := by
      calc
        (Finset.univ.image slot).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_image_le
        _ = n := Finset.card_fin n
        _ < n + 1 := Nat.lt_succ_self n
        _ = (Finset.univ : Finset (Fin (n + 1))).card := (Finset.card_fin (n + 1)).symm
    have hsdiff : (Finset.univ \ Finset.univ.image slot).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨c, hc⟩ := hsdiff
    have hc_not : ∀ i : Fin n, slot i ≠ c := by
      intro i hi
      have hmem : c ∈ Finset.univ.image slot :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
      exact (Finset.mem_sdiff.mp hc).2 hmem
    let q : Fin n → ℤ := fun i =>
      if v i % P < (c.val : ℤ) * W then v i / P - 1 else v i / P
    refine ⟨cell (c, q), ⟨(c, q), rfl⟩, ?_⟩
    intro i
    have hv_eq := Int.mul_ediv_add_emod (v i) P
    have hr0 : 0 ≤ v i % P := Int.emod_nonneg (v i) (ne_of_gt hPpos)
    have hr1 : v i % P < P := Int.emod_lt_of_pos (v i) hPpos
    have hdiv := Int.mul_ediv_add_emod (v i % P) W
    have hm0 : 0 ≤ (v i % P) % W := Int.emod_nonneg _ (ne_of_gt hWpos)
    have hm1 : (v i % P) % W < W := Int.emod_lt_of_pos _ hWpos
    have hq0 : 0 ≤ (v i % P) / W := by nlinarith
    have hne_c : (v i % P) / W ≠ (c.val : ℤ) := by
      intro heq
      apply hc_not i
      apply Fin.ext
      dsimp only [slot]
      omega
    have hc_le : (c.val : ℤ) ≤ (n : ℤ) := by
      have := c.isLt
      omega
    have hP_def : P = ((n : ℤ) + 1) * W := rfl
    have hW_def : W = 2 * (R : ℤ) + 1 := rfl
    dsimp only [q]
    split_ifs with hlt
    · constructor <;> nlinarith
    · have hge : ((c.val : ℤ) + 1) * W ≤ v i % P := by
        have hgt : (c.val : ℤ) + 1 ≤ (v i % P) / W := by
          by_contra hle'
          have : (v i % P) / W ≤ (c.val : ℤ) - 1 := by omega
          have : v i % P < (c.val : ℤ) * W := by nlinarith
          exact hlt this
        nlinarith
      constructor <;> nlinarith
  · rintro U ⟨⟨c, q⟩, rfl⟩ x hx y hy
    rw [within_iff_l1Norm_le M h2]
    unfold l1Norm
    have hterm : ∀ i : Fin n, (coord M h2 y i - coord M h2 x i).natAbs ≤ (n + 1) * (2 * R + 1) := by
      intro i
      have hxi := hx i
      have hyi := hy i
      have hPnat : P = ((n + 1) * (2 * R + 1) : ℕ) := by
        dsimp only [P, W]
        push_cast
        ring
      have hdiff1 : coord M h2 y i - coord M h2 x i ≤ P := by linarith
      have hdiff2 : -(coord M h2 y i - coord M h2 x i) ≤ P := by linarith
      omega
    calc
      ∑ i : Fin n, (coord M h2 y i - coord M h2 x i).natAbs
        ≤ ∑ _i : Fin n, ((n + 1) * (2 * R + 1)) := Finset.sum_le_sum fun i _ => hterm i
      _ = n * ((n + 1) * (2 * R + 1)) := by simp
  · intro z
    classical
    let hit : Set (Set (ArtinGroup M)) := {U | U ∈ cover ∧ ∃ y ∈ U, Within M R z y}
    let color : Set (ArtinGroup M) → Fin (n + 1) := fun U =>
      if h : U ∈ cover then h.choose.1 else 0
    have hinj : Set.InjOn color hit := by
      intro U₁ hU₁ U₂ hU₂ hcol
      rcases hU₁ with ⟨hcov₁, y₁, hy₁U, hy₁R⟩
      rcases hU₂ with ⟨hcov₂, y₂, hy₂U, hy₂R⟩
      dsimp only [color] at hcol
      rw [dif_pos hcov₁, dif_pos hcov₂] at hcol
      set p₁ := hcov₁.choose
      set p₂ := hcov₂.choose
      have hp₁ : cell p₁ = U₁ := hcov₁.choose_spec
      have hp₂ : cell p₂ = U₂ := hcov₂.choose_spec
      have hc_eq : p₁.1 = p₂.1 := hcol
      have hy₁ : inCell p₁.1 p₁.2 (coord M h2 y₁) := by
        rw [← hp₁] at hy₁U
        exact hy₁U
      have hy₂ : inCell p₁.1 p₂.2 (coord M h2 y₂) := by
        rw [← hp₂] at hy₂U
        rw [hc_eq]
        exact hy₂U
      have hd₁ : l1Norm (coord M h2 y₁ - coord M h2 z) ≤ R :=
        (within_iff_l1Norm_le M h2 R z y₁).mp hy₁R
      have hd₂ : l1Norm (coord M h2 y₂ - coord M h2 z) ≤ R :=
        (within_iff_l1Norm_le M h2 R z y₂).mp hy₂R
      have hd12 : l1Norm (coord M h2 y₂ - coord M h2 y₁) ≤ 2 * R := by
        have hsub : coord M h2 y₂ - coord M h2 y₁ =
            (coord M h2 y₂ - coord M h2 z) + -(coord M h2 y₁ - coord M h2 z) := by
          ext i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
          ring
        rw [hsub]
        calc
          l1Norm ((coord M h2 y₂ - coord M h2 z) + -(coord M h2 y₁ - coord M h2 z))
            ≤ l1Norm (coord M h2 y₂ - coord M h2 z) +
                l1Norm (-(coord M h2 y₁ - coord M h2 z)) := l1Norm_add_le _ _
          _ = l1Norm (coord M h2 y₂ - coord M h2 z) +
                l1Norm (coord M h2 y₁ - coord M h2 z) := by rw [l1Norm_neg]
          _ ≤ R + R := Nat.add_le_add hd₂ hd₁
          _ = 2 * R := by omega
      have hq_eq : p₁.2 = p₂.2 := by
        ext i
        by_contra hne
        have hterm_le : (coord M h2 y₂ i - coord M h2 y₁ i).natAbs ≤ 2 * R := by
          have hle_sum :
              (coord M h2 y₂ i - coord M h2 y₁ i).natAbs ≤
                l1Norm (coord M h2 y₂ - coord M h2 y₁) :=
            Finset.single_le_sum (f := fun j => (coord M h2 y₂ j - coord M h2 y₁ j).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          exact hle_sum.trans hd12
        have hxi := hy₁ i
        have hyi := hy₂ i
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hstep : p₁.2 i + 1 ≤ p₂.2 i := by omega
          have hmul : (p₁.2 i + 1) * P ≤ p₂.2 i * P :=
            mul_le_mul_of_nonneg_right hstep (le_of_lt hPpos)
          have hgap : 2 * (R : ℤ) + 1 ≤ coord M h2 y₂ i - coord M h2 y₁ i := by linarith
          omega
        · have hstep : p₂.2 i + 1 ≤ p₁.2 i := by omega
          have hmul : (p₂.2 i + 1) * P ≤ p₁.2 i * P :=
            mul_le_mul_of_nonneg_right hstep (le_of_lt hPpos)
          have hgap : 2 * (R : ℤ) + 1 ≤ coord M h2 y₁ i - coord M h2 y₂ i := by linarith
          omega
      have hp_eq : p₁ = p₂ := Prod.ext hc_eq hq_eq
      rw [← hp₁, ← hp₂, hp_eq]
    calc
      hit.encard ≤ (Set.univ : Set (Fin (n + 1))).encard :=
        Set.encard_le_encard_of_injOn (fun _ _ => Set.mem_univ _) hinj
      _ = (n : ENat) + 1 := by
        simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]

private theorem h1_proof : OMA.R_arxiv_2203_05746_R1.H1 := by
  intro n M hn hcase
  rcases hcase with h0 | h2
  · exact asdimLe_mono (one_le_cliqueNum M hn) (asdimLe_free M h0)
  · exact asdimLe_mono (rank_le_cliqueNum_of_eq_two M h2) (asdimLe_abelian M h2)

end OMA.P_arxiv_2203_05746_R1_H1

theorem OMA.solution : OMA.R_arxiv_2203_05746_R1.H1 :=
  OMA.P_arxiv_2203_05746_R1_H1.h1_proof
