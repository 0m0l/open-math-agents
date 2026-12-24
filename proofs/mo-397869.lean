import OMAStatements.S_mo_397869
import Mathlib

-- Problem: mo-397869
-- Upstream: https://mathoverflow.net/questions/397869
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_397869
open OMA.S_mo_397869

variable {B : Type} [CommRing B]
variable {M : Type} [AddCommGroup M] [Module (ℚ × B) M]

lemma enoughMaps (n : ℕ) :
    ∃ f : (Fin n → ℚ × B) →ₗ[ℚ × B] M,
      f.range = ⊤ ∨ n ≤ Order.height f.range := by
  induction n with
  | zero => exact ⟨0, Or.inr (by simp)⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ : ∃ x : M, f.range ≠ ⊤ → x ∉ f.range := by
      by_cases h : f.range = ⊤
      · exact ⟨0, by simp [h]⟩
      · rw [Submodule.eq_top_iff'] at h
        push Not at h
        exact ⟨h.choose, fun _ => h.choose_spec⟩
    let g := (LinearMap.toSpanSingleton (ℚ × B) M x).coprod f
    let e := (Fin.consLinearEquiv (ℚ × B) (fun _ : Fin (n+1) => ℚ × B)).symm
    refine ⟨g.comp e.toLinearMap, ?_⟩
    rw [LinearMap.range_comp_of_range_eq_top g (LinearMap.range_eq_top.mpr e.surjective)]
    unfold g
    rw [LinearMap.range_coprod, ← LinearMap.span_singleton_eq_range]
    by_cases h : f.range = ⊤
    · simp [h]
    right
    have lt : f.range < Submodule.span (ℚ × B) {x} ⊔ f.range :=
      lt_of_le_not_ge le_sup_right fun he =>
        hx h (he (Submodule.mem_sup_left (Submodule.subset_span (by simp))))
    rw [Nat.cast_succ]
    exact (add_le_add_left (hf.resolve_left h) _).trans (Order.height_add_one_le lt)

lemma splitCase (h : IsIndecomposable (ℚ × B) M) :
    (∀ x : M, ((0, 1) : ℚ × B) • x = x) ∨ Module.length (ℚ × B) M = 1 := by
  let e : ℚ × B := (1, 0)
  let d : ℚ × B := (0, 1)
  have ed : e + d = 1 := by ext <;> simp [e,d]
  have de : d * e = 0 := by ext <;> simp [e,d]
  let p : M →ₗ[ℚ × B] M := e • LinearMap.id
  have hp : IsCompl p.range p.ker := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr ?_)⟩
    · rintro _ ⟨x,rfl⟩ hx
      change e • e • x = 0 at hx
      rw [← mul_smul, show e * e = e by ext <;> simp [e]] at hx
      exact hx
    · intro x
      refine Submodule.mem_sup.mpr ⟨e • x, ⟨x,rfl⟩, d • x, ?_, by rw [← add_smul, ed, one_smul]⟩
      change e • d • x = 0
      rw [← mul_smul, mul_comm, de, zero_smul]
  rcases h.2 _ _ hp with hh|hh
  · left
    intro x
    have hz : e • x = 0 := (Submodule.eq_bot_iff _).mp hh _ ⟨x,rfl⟩
    simpa [add_smul,hz,d] using congrArg (fun a : ℚ × B => a • x) ed
  right
  have he (x : M) : e • x = x := by
    have hz : d • x = 0 := (Submodule.eq_bot_iff _).mp hh _ (by
      change e • d • x = 0
      rw [← mul_smul, mul_comm, de, zero_smul])
    simpa [add_smul,hz] using congrArg (fun a : ℚ × B => a • x) ed
  let : SMul ℚ M := ⟨fun a x => (a, (0 : B)) • x⟩
  let : Module ℚ M := Module.ofMinimalAxioms
    (fun a x y => smul_add (a, (0 : B)) x y)
    (fun a b x => by
      change (a+b, (0 : B)) • x = (a, (0 : B)) • x + (b, (0 : B)) • x
      rw [← add_smul]; simp)
    (fun a b x => by
      change (a*b, (0 : B)) • x = (a, (0 : B)) • (b, (0 : B)) • x
      rw [← mul_smul]; simp) he
  have ha (a : ℚ × B) (x : M) : a • x = a.1 • x := by
    calc
      _ = a • e • x := by rw [he]
      _ = (a.1, (0 : B)) • x := by rw [← mul_smul]; congr 1; ext <;> simp [e]
  have := h.1
  rw [Module.length_eq_one_iff, isSimpleModule_iff, isSimpleOrder_iff]
  refine ⟨inferInstance, fun P => ?_⟩
  let U : Submodule ℚ M := { P.toAddSubmonoid with
    smul_mem' := fun a _ hx => P.smul_mem (a, (0 : B)) hx }
  obtain ⟨V,hV⟩ := U.exists_isCompl
  let Q : Submodule (ℚ × B) M := { V.toAddSubmonoid with
    smul_mem' := fun a x hx => by rw [ha]; exact V.smul_mem _ hx }
  have hc : IsCompl P Q := by
    refine ⟨Submodule.disjoint_def.mpr (fun x hx hy => (Submodule.disjoint_def.mp hV.disjoint) x hx hy),
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun x => Submodule.mem_sup.mpr ?_)⟩
    have hv := Submodule.mem_sup.mp (Submodule.eq_top_iff'.mp hV.sup_eq_top x)
    exact hv
  rcases h.2 _ _ hc with H|H
  · exact Or.inl H
  · exact Or.inr (by simpa [H] using hc.sup_eq_top)

lemma fixed [Finite B] (n : ℕ) (hn : n ≠ 1)
    (H : HasInfinitelyManyIndecomposablesOfLength (ℚ × B) n) : False := by
  obtain ⟨X, G, L, len, ind, diff⟩ := H
  have gen (i : ℕ) : ∃ f : (Fin (n+1) → ℚ × B) →ₗ[ℚ × B] X i, Function.Surjective f := by
    obtain ⟨f,hf⟩ := enoughMaps (B := B) (M := X i) (n+1)
    refine ⟨f, LinearMap.range_eq_top.mp (hf.resolve_right fun h => ?_)⟩
    have hh := h.trans (Order.height_mono (show f.range ≤ ⊤ from le_top))
    rw [← Module.length_eq_height, len] at hh
    exact (by exact_mod_cast Nat.not_succ_le_self n : ¬ ((n+1 : ℕ) : ℕ∞) ≤ n) hh
  choose f hf using gen
  let code (i : ℕ) : Set (Fin (n+1) → B) := {v | f i (fun j => (0,v j)) = 0}
  have key (i : ℕ) (v : Fin (n+1) → ℚ × B) :
      v ∈ (f i).ker ↔ (fun j => (v j).2) ∈ code i := by
    have hd := (splitCase (ind i)).resolve_right fun h => hn (by exact_mod_cast (len i).symm.trans h)
    have hv : (fun j => ((0 : ℚ), (v j).2)) = ((0,1) : ℚ × B) • v := by
      funext j
      ext <;> simp [smul_eq_mul]
    change f i v = 0 ↔ f i (fun j => (0,(v j).2)) = 0
    rw [hv, map_smul, hd]
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite code
  have hk : (f i).ker = (f j).ker := by
    ext v
    rw [key, key, he]
  exact (diff i j hij).false (((f i).quotKerEquivOfSurjective (hf i)).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans ((f j).quotKerEquivOfSurjective (hf j))))

abbrev F := ZMod 2
abbrev D := TrivSqZeroExt F (F × F)
abbrev A := ℚ × D
instance : Finite D := Finite.of_equiv (F × F × F) (Equiv.refl _)

abbrev V (n : ℕ) := Fin (n+1) → F
abbrev W (n : ℕ) := V n × V n

variable {n : ℕ}

def shift (v : V n) : V n := fun i =>
  if h : i.val + 1 < n+1 then v ⟨i.val + 1,h⟩ else 0

def act (a : A) (v : W n) : W n :=
  (a.2.fst • v.1, a.2.fst • v.2 + a.2.snd.1 • v.1 + a.2.snd.2 • shift v.1)

lemma act_add (a : A) (x y : W n) : act a (x+y) = act a x + act a y := by
  ext i <;> simp [act,shift,smul_eq_mul]; split_ifs <;> ring

lemma add_act (a b : A) (x : W n) : act (a+b) x = act a x + act b x := by
  ext i <;> simp [act,smul_eq_mul] <;> ring

lemma mul_act (a b : A) (x : W n) : act (a*b) x = act a (act b x) := by
  ext i <;> simp [act,shift,smul_eq_mul,mul_assoc]; split_ifs <;> ring!

lemma one_act (x : W n) : act 1 x = x := by
  simp [act]

instance action (n : ℕ) : Module A (W n) :=
  letI : SMul A (W n) := ⟨act⟩
  Module.ofMinimalAxioms act_add add_act mul_act one_act

def r : A := (0, TrivSqZeroExt.inr (1,0))
def s : A := (0, TrivSqZeroExt.inr (0,1))

lemma r_apply (v : W n) : r • v = ((0,v.1) : W n) := by
  change act r v = _
  simp [act,r]

lemma s_apply (v : W n) : s • v = ((0,shift v.1) : W n) := by
  change act s v = _
  simp [act,s]

lemma stable (P Q : Submodule A (W n)) (hc : IsCompl P Q) (v : V n)
    (hv : ((0,v) : W n) ∈ P) : ((0,shift v) : W n) ∈ P := by
  obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp
    (Submodule.eq_top_iff'.mp hc.sup_eq_top ((v,0) : W n))
  have hr : r • q = 0 := by
    refine Submodule.disjoint_def.mp hc.disjoint _ ?_ (Q.smul_mem r hq)
    have h : r • p + r • q = ((0,v) : W n) := by
      rw [← smul_add, he, r_apply]
    rw [← h] at hv
    exact (P.add_mem_iff_right (P.smul_mem r hp)).mp hv
  rw [r_apply] at hr
  have hq0 : q.1 = 0 := congrArg Prod.snd hr
  have hpv : p.1 = v := by simpa [hq0] using congrArg Prod.fst he
  have hs := P.smul_mem s hp
  rwa [s_apply, hpv] at hs

def unitVec (n : ℕ) : V n := fun i => if i.val = 0 then 1 else 0

lemma reach (P Q : Submodule A (W n)) (hc : IsCompl P Q)
    (k : ℕ) (v : V n) (hv : ((0,v) : W n) ∈ P) (hne : v ≠ 0)
    (hb : ∀ i : Fin (n+1), k ≤ i.val → v i = 0) :
    ((0,unitVec n) : W n) ∈ P := by
  induction k generalizing v with
  | zero => exact (hne (funext fun i => hb i (Nat.zero_le _))).elim
  | succ k ih =>
    by_cases hz : shift v = 0
    · have hpos (i : Fin (n+1)) (hi : i.val ≠ 0) : v i = 0 := by
        let j : Fin (n+1) := ⟨i.val-1, by omega⟩
        have hj : j.val+1 = i.val := by simp [j, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
        have hh := congrFun hz j
        simp only [shift, dif_pos (show j.val+1 < n+1 by omega), Pi.zero_apply] at hh
        simpa [hj] using hh
      have h0 : v 0 ≠ 0 := by
        intro h
        apply hne
        funext i
        by_cases hi : i.val = 0
        · rw [show i = 0 from Fin.ext hi]; exact h
        exact hpos i hi
      have h1 : v 0 = 1 := by
        generalize v 0 = a at *
        revert h0
        exact (by decide : ∀ a : F, a ≠ 0 → a = 1) a
      have hu : v = unitVec n := by
        funext i
        unfold unitVec
        split_ifs with hi
        · rw [show i = 0 from Fin.ext hi]; exact h1
        exact hpos i hi
      rwa [← hu]
    · refine ih _ (stable P Q hc v hv) hz ?_
      intro i hi
      unfold shift
      split_ifs
      · exact hb _ (by simp; omega)
      · rfl

lemma containsVec (P Q : Submodule A (W n)) (hc : IsCompl P Q) (h : P ≠ ⊥) :
    ((0,unitVec n) : W n) ∈ P := by
  obtain ⟨⟨x,y⟩,hp,hne⟩ := P.ne_bot_iff.mp h
  by_cases hx : x = 0
  · subst x
    exact reach P Q hc (n+1) y hp (by simpa using hne) (fun i hi => (not_le.mpr i.isLt hi).elim)
  have hr := P.smul_mem r hp
  rw [r_apply] at hr
  exact reach P Q hc (n+1) x hr hx (fun i hi => (not_le.mpr i.isLt hi).elim)

lemma indec (n : ℕ) : IsIndecomposable A (W n) := by
  refine ⟨inferInstance, fun P Q hc => ?_⟩
  by_contra! h
  have he := Submodule.disjoint_def.mp hc.disjoint _ (containsVec P Q hc h.1)
    (containsVec Q P hc.symm h.2)
  have hz : unitVec n = 0 := congrArg Prod.snd he
  simpa [unitVec] using congrFun hz 0

lemma many : HasInfinitelyManyIndecomposables A := by
  refine ⟨W, fun _ => inferInstance, action, fun _ => Module.Finite.of_finite, indec, ?_⟩
  intro i j hij
  refine ⟨fun e => hij ?_⟩
  have h := Fintype.card_congr e.toEquiv
  simp only [W,V,F,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin,← pow_add] at h
  have hh := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective h
  omega

end OMA.Aux_mo_397869

open OMA.Aux_mo_397869

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397869.main) := by
  intro H
  apply H A A many
  apply (Set.finite_singleton (1 : ℕ)).subset
  intro n hn
  exact show n = 1 from by_contra fun h => fixed n h hn
