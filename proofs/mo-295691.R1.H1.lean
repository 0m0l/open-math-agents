import OMAReductions.R_mo_295691_R1
import Mathlib.Tactic.Group

-- Credit: @vavo
variable {G X : Type} [Group G] [MulAction G X] [Finite X]

-- On a finite set, forward stability under the generators suffices.
private theorem stable {S : Set X} {T : Set G}
    (h : ∀ g ∈ T, ∀ x ∈ S, g • x ∈ S) (g : G) (hg : g ∈ Subgroup.closure T) :
    ∀ x ∈ S, g • x ∈ S := by
  induction hg using Subgroup.closure_induction with
  | mem a ha => exact h a ha
  | one => simp
  | mul a b _ _ ha hb =>
    intro x hx
    rw [mul_smul]
    exact ha _ (hb _ hx)
  | inv a _ ha =>
    let f : S → S := fun x => ⟨a • x.val, ha _ x.property⟩
    have inj : Function.Injective f := fun x y e =>
      Subtype.ext (MulAction.injective a (congrArg Subtype.val e))
    intro x hx
    obtain ⟨y,hy⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
    have eq : a • y.val = x := congrArg Subtype.val hy
    rw [← eq, inv_smul_smul]
    exact y.property

private theorem cycleData (I : Subgroup G) (F : G)
    (hn : ∀ z : G, F * z * F⁻¹ ∈ I ↔ z ∈ I) (x : X) :
    ∃ d : ℕ, (∃ y : I, F ^ (d + 1) • x = y.val • x) ∧
      (∀ g ∈ Subgroup.closure ((I : Set G) ∪ {F}),
        ∃ i : Fin (d + 1), ∃ y : I, g • x = y.val • (F ^ i.val • x)) ∧
      (∀ i j : Fin (d + 1), ∀ y : I,
        F ^ i.val • x = y.val • (F ^ j.val • x) → i = j) := by
  classical
  let P (n : ℕ) := ∃ y : I, F ^ (n + 1) • x = y.val • x
  have ex : ∃ n, P n := by
    let σ := MulAction.toPermHom G X
    have hp := orderOf_pos (σ F)
    refine ⟨orderOf (σ F) - 1, 1, ?_⟩
    rw [Nat.sub_add_cancel hp, Subgroup.coe_one, one_smul]
    change σ (F ^ orderOf (σ F)) x = x
    rw [map_pow, pow_orderOf_eq_one]
    rfl
  let d := Nat.find ex
  have ret : P d := Nat.find_spec ex
  refine ⟨d,ret,?_,?_⟩
  · let S : Set X := {u | ∃ i : Fin (d + 1), ∃ y : I, u = y.val • (F ^ i.val • x)}
    have start : x ∈ S := ⟨0,1,by simp⟩
    intro g hg
    refine stable (S := S) ?_ g hg x start
    rintro a ha u ⟨i,y,rfl⟩
    rcases ha with ha | ha
    · exact ⟨i, (⟨a,ha⟩ : I) * y, by rw [Subgroup.coe_mul, mul_smul]⟩
    · change a = F at ha
      subst a
      let z : I := ⟨_, (hn y.val).mpr y.property⟩
      have shift : F • (y.val • (F ^ i.val • x)) = z.val • (F ^ (i.val+1) • x) := by
        rw [← mul_smul, ← mul_smul, ← mul_smul, pow_succ']
        congr 1
        change F * y.val * F ^ i.val = F * y.val * F⁻¹ * (F * F ^ i.val)
        group
      rw [shift]
      by_cases e : i.val = d
      · obtain ⟨w,hw⟩ := ret
        exact ⟨0,z*w,by rw [e,hw]; simp [mul_smul]⟩
      · exact ⟨⟨i.val+1,by omega⟩,z,rfl⟩
  · have lower (i j : Fin (d+1)) (y : I) (lt : j < i)
        (e : F ^ i.val • x = y.val • (F ^ j.val • x)) : False := by
      have norm (n : ℕ) (a : G) (ha : a ∈ I) : (F ^ n)⁻¹ * a * F ^ n ∈ I := by
        induction n with
        | zero => simpa using ha
        | succ n ih =>
          apply (hn _).mp
          rw [pow_succ, mul_inv_rev]
          convert ih using 1
          group
      have small : P (i.val - j.val - 1) := by
        refine ⟨⟨_,norm j.val y.val y.property⟩,?_⟩
        have eq := congrArg (fun u => (F ^ j.val)⁻¹ • u) e
        rw [show i.val = j.val + (i.val - j.val - 1 + 1) by omega, pow_add, mul_smul] at eq
        simpa only [inv_smul_smul, mul_smul] using eq
      have bound : d ≤ i.val - j.val - 1 := Nat.find_min' ex small
      omega
    intro i j y e
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (lower j i y⁻¹ lt (by rw [e, Subgroup.coe_inv, inv_smul_smul])).elim
    · exact eq
    · exact (lower i j y gt e).elim

private theorem liftEq (H : Subgroup G) (a b : G) (e : (a : G ⧸ H) = b) :
    ∃ h : H, a = b * h.val := by
  exact ⟨⟨_,QuotientGroup.eq.mp e.symm⟩, (mul_inv_cancel_left b a).symm⟩

theorem OMA.solution : OMA.R_mo_295691_R1.H1 := by
  intro G _ H I _ F hn
  let D := Subgroup.closure ((I : Set G) ∪ {F})
  let O := MulAction.orbitRel.Quotient D (G ⧸ H)
  have reps (o : O) : ∃ g : G, Quotient.mk'' (g : G ⧸ H) = o := by
    obtain ⟨u,rfl⟩ := Quotient.exists_rep o
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective u
    exact ⟨g,rfl⟩
  choose g hg using reps
  choose d ret cover uniq using fun o => cycleData I F hn (g o : G ⧸ H)
  choose x hx using ret
  choose h hh using fun o => liftEq H (F ^ (d o + 1) * g o) ((x o).val * g o) (hx o)
  refine ⟨g,d,h,x,hg,hh,?_,?_⟩
  · intro u
    let o : O := Quotient.mk'' (u : G ⧸ H)
    have e : Quotient.mk'' (u : G ⧸ H) = (Quotient.mk'' (g o : G ⧸ H) : O) := (hg o).symm
    obtain ⟨z,hz⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact' e))
    obtain ⟨i,y,hy⟩ := cover o z.val z.property
    obtain ⟨t,ht⟩ := liftEq H u (y.val * (F ^ i.val * g o)) (hz.symm.trans hy)
    exact ⟨⟨o,i⟩,y,t,ht⟩
  · rintro ⟨o,i⟩ ⟨p,j⟩ y t e
    change F ^ i.val * g o = y.val * (F ^ j.val * g p) * t.val at e
    have eq : F ^ i.val • (g o : G ⧸ H) = y.val • (F ^ j.val • (g p : G ⧸ H)) := by
      change (↑(F ^ i.val * g o) : G ⧸ H) = ↑(y.val * (F ^ j.val * g p))
      rw [e, QuotientGroup.mk_mul_of_mem _ t.property]
    have same (a : G) (ha : a ∈ D) (q : O) :
        (Quotient.mk'' (a • (g q : G ⧸ H)) : O) = q := by
      refine Eq.trans ?_ (hg q)
      exact Quotient.sound' (MulAction.orbitRel_apply.mpr
        (MulAction.mem_orbit_iff.mpr ⟨⟨a,ha⟩,rfl⟩))
    have hf : F ∈ D := Subgroup.subset_closure (Or.inr rfl)
    have hy : y.val ∈ D := Subgroup.subset_closure (Or.inl y.property)
    have op : o = p := by
      refine (same _ (D.pow_mem hf i.val) o).symm.trans ?_
      rw [eq, ← mul_smul]
      exact same _ (D.mul_mem hy (D.pow_mem hf j.val)) p
    subst p
    rw [uniq o i j y eq]
