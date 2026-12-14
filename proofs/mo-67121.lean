import OMAStatements.S_mo_67121
import Mathlib
open CategoryTheory
universe u
theorem OMA.solution : type_of% @OMA.S_mo_67121.main := by
  classical
  rintro k _ ⟨A, _, _, e, hf, hi⟩
  let R := ModuleCat.of A A
  let G := e.inverse.obj R
  let p (n : ℕ) : G ⟶ G := fun i => if i = n then 𝟙 _ else 0
  let f (n : ℕ) : R ⟶ R := e.inverse.preimage (p n)
  let S : Submodule A A := ⨆ n, LinearMap.range (f n).hom
  have hS : S = ⊤ := by
    let Q := ModuleCat.of A (A ⧸ S)
    let q : R ⟶ Q := ModuleCat.ofHom S.mkQ
    have hq (n : ℕ) : f n ≫ q = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (Submodule.Quotient.mk_eq_zero S).2
        ((le_iSup (fun j => LinearMap.range (f j).hom) n) ⟨x, rfl⟩)
    have hz : e.inverse.map q = (fun _ => 0) := by
      funext n
      have h := congrArg (fun t : R ⟶ Q => e.inverse.map t) (hq n)
      change e.inverse.map (f n ≫ q) = e.inverse.map 0 at h
      simp only [Functor.map_comp,f,Functor.map_preimage,hi] at h
      have ht := congrFun h n
      simpa [Pi.comp_apply,p] using ht
    have hzero : q = 0 := e.inverse.map_injective (by rw [hi]; exact hz)
    apply le_antisymm le_top
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero S).mp
    exact congrArg (fun t : R ⟶ Q => t x) hzero
  have hm : (1 : A) ∈ S := by rw [hS]; trivial
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hm
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset s
  have kill (i : ℕ) (hmem : i ∈ s) : f i ≫ f m = 0 := by
    apply e.inverse.map_injective
    simp only [Functor.map_comp, f, Functor.map_preimage, hi]
    funext j
    by_cases hj : j = i
    · subst j
      simp [Pi.comp_apply,p, show i ≠ m from fun h => hm (h ▸ hmem)]
    · simp [Pi.comp_apply,p,hj]
  have hker : (⨆ i ∈ s, LinearMap.range (f i).hom) ≤ LinearMap.ker (f m).hom := by
    refine iSup_le fun i => iSup_le fun hmem => ?_
    rintro _ ⟨x,rfl⟩
    exact congrArg (fun t : R ⟶ R => t x) (kill i hmem)
  have hone : (f m).hom (1 : A) = 0 := hker hs
  have hfm : f m = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := (f m).hom.map_smul (x : A) (1 : A)
    rw [hone, smul_zero] at h
    simpa [R] using h
  have hpm : p m = fun _ => 0 := by
    rw [← e.inverse.map_preimage (p m), ← hi R R]
    exact congrArg (fun t : R ⟶ R => e.inverse.map t) hfm
  have hid : 𝟙 (G m) = 0 := by simpa [p] using congrFun hpm m
  let V : ℕ → ModuleCat.{u_1} k := fun _ => ModuleCat.of k k
  let d : V ⟶ V := fun i => if i = m then 𝟙 _ else 0
  have hall (b : G ⟶ V) : b ≫ d = fun _ => 0 := by
    funext i
    by_cases h : i = m
    · subst i
      have hb := congrArg (fun t : G m ⟶ G m => t ≫ b m) hid
      simpa [Pi.comp_apply,d] using hb
    · simp [Pi.comp_apply,d,h]
  let T := e.functor.obj V
  have hD : e.functor.map d = 0 := by
    apply ModuleCat.hom_ext
    ext x
    let b : R ⟶ T := ModuleCat.ofHom (LinearMap.toSpanSingleton A T x)
    let a : G ⟶ V := e.functor.preimage ((e.counitIso.app R).hom ≫ b)
    have h := congrArg (fun t : G ⟶ V => e.functor.map t) (hall a)
    simp only [Functor.map_comp, a, Functor.map_preimage, hf, Category.assoc] at h
    have hb : b ≫ e.functor.map d = 0 := (cancel_epi (e.counitIso.app R).hom).mp (by simpa using h)
    have he := congrArg (fun t : R ⟶ T => t 1) hb
    change (e.functor.map d).hom ((1 : A) • x) = 0 at he
    simpa using he
  have hd : d = fun _ => 0 := e.functor.map_injective (by rw [hf]; exact hD)
  have h1 := congrArg (fun t : V m ⟶ V m => t (1 : k)) (congrFun hd m)
  simpa [d,V] using h1
