import OMAStatements.S_arxiv_2307_15148

open OMA.S_arxiv_2307_15148

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_15148.main := by
  intro Obj Hom A inst T
  have compose {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y) (x : A X) :
      T.push g (T.push f x) = T.push (T.comp g f) x := by
    rw [T.push_comp]
    rfl
  have mulClosed {X : Obj} (a x : A X) (hx : IsAnisoClass T x) :
      IsAnisoClass T (a * x) := by
    obtain ⟨Q, f, y, hQ, rfl⟩ := hx
    exact ⟨Q, f, y * T.pull f a, hQ, (T.proj_formula f y a).trans (mul_comm _ _)⟩
  have pushClosed {X Y : Obj} (h : Hom X Y) (x : A X) (hx : IsAnisoClass T x) :
      IsAnisoClass T (T.push h x) := by
    obtain ⟨Q, f, y, hQ, rfl⟩ := hx
    exact ⟨Q, T.comp h f, y, hQ, (compose h f y).symm⟩
  have pullClosed {X Y : Obj} (g : Hom Y X) (x : A X) (hx : IsAnisoClass T x) :
      IsAnisoClass T (T.pull g x) := by
    obtain ⟨Q, f, y, hQ, rfl⟩ := hx
    have hprod : IsAniso T (T.prod Y Q) := by
      intro z
      rw [← T.toPt_comp (T.snd Y Q), T.push_comp]
      exact hQ _
    let z := T.push (T.prodMk f (T.id Q)) y
    have hz : T.push (T.fst X Q) z = T.push f y := by
      unfold z
      rw [compose, T.fst_prodMk]
    rw [← hz, T.base_change_proj]
    exact ⟨T.prod Y Q, T.fst Y Q, _, hprod, rfl⟩
  refine ⟨?_, @pushClosed, @pullClosed, ?_⟩
  · intro X
    refine ⟨{ carrier := {x : A X | IsAnisoClass T x}
              add_mem' := ?_
              zero_mem' := ?_
              smul_mem' := ?_ }, rfl⟩
    · rintro x y ⟨Q, f, u, hQ, rfl⟩ ⟨R, g, v, hR, rfl⟩
      refine ⟨T.coprod Q R, T.copair f g,
        T.push (T.inl Q R) u + T.push (T.inr Q R) v, ?_, ?_⟩
      · intro z
        rw [← T.coprod_decomp Q R z, map_add, compose, compose,
          T.toPt_comp, T.toPt_comp, hQ, hR, zero_add]
      · rw [map_add, compose, compose, T.copair_inl, T.copair_inr]
    · refine ⟨T.empty, T.fromEmpty X, 0, ?_, map_zero _⟩
      intro x
      rw [T.empty_subsingleton x 0, map_zero]
    · intro a x hx
      exact mulClosed a x hx
  · intro X Y α x hx
    exact pushClosed (T.snd X Y) _ (mulClosed α _ (pullClosed (T.fst X Y) x hx))
