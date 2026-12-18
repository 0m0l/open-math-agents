import OMAStatements.S_mo_189231
import Mathlib
open OMA.S_mo_189231
private def lam (f : Finset ℕ → A) : A := {z | ∃ u n, z = edge u n ∧ n ∈ f u}
private theorem beta (f : Finset ℕ → A) (b : A) (n : ℕ) : n ∈ app (lam f) b ↔ ∃ u : Finset ℕ, ↑u ⊆ b ∧ n ∈ f u := by
  constructor
  · rintro ⟨u,hu,v,m,h,hm⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Encodable.encode_injective h)
    exact ⟨u,hu,hm⟩
  · rintro ⟨u,hu,h⟩
    exact ⟨u,hu,u,n,rfl,h⟩
private theorem monoApp {a b c d : A} (h : a ⊆ c) (j : b ⊆ d) : app a b ⊆ app c d := by
  rintro n ⟨u,hu,he⟩
  exact ⟨u,hu.trans j,h he⟩
private theorem eval3 (f : Finset ℕ → Finset ℕ → Finset ℕ → A) (a b c : A) (n : ℕ) : n ∈ app (app (app (lam fun u => lam fun v => lam (f u v)) a) b) c ↔ ∃ u v w : Finset ℕ, ↑u ⊆ a ∧ ↑v ⊆ b ∧ ↑w ⊆ c ∧ n ∈ f u v w := by
  constructor
  · rintro ⟨w,hw,v,hv,h⟩
    obtain ⟨u,hu,h⟩ := (beta _ _ _).mp h
    have hh : n ∈ app (app (lam fun v => lam (f u v)) b) c := ⟨w,hw,v,hv,h⟩
    obtain ⟨w,hw,h⟩ := hh
    obtain ⟨v,hv,h⟩ := (beta _ _ _).mp h
    obtain ⟨w',hw',h'⟩ := (beta _ _ _).mp (show n ∈ app (lam (f u v)) c from ⟨w,hw,h⟩)
    exact ⟨u,v,w',hu,hv,hw',h'⟩
  · rintro ⟨u,v,w,hu,hv,hw,h⟩
    exact ⟨w,hw,v,hv,(beta _ _ _).mpr ⟨u,hu,v,edge w n,rfl,w,n,rfl,h⟩⟩
theorem OMA.solution : type_of% @OMA.S_mo_189231.main := by
  classical
  constructor
  · refine ⟨lam (fun u => lam fun _ => ↑u), lam (fun u => lam fun v => lam fun w => app (app ↑u ↑w) (app ↑v ↑w)), ?_, ?_⟩
    · intro a b
      ext n
      constructor
      · rintro ⟨v,hv,h⟩
        obtain ⟨u,hu,h⟩ := (beta _ _ _).mp h
        obtain ⟨_,_,h⟩ := (beta _ _ _).mp (show n ∈ app (lam fun _ => ↑u) b from ⟨v,hv,h⟩)
        exact hu h
      · intro h
        exact ⟨∅,by simp,(beta _ _ _).mpr ⟨{n},by simpa,∅,n,rfl,by simp⟩⟩
    · intro a b c
      ext n
      rw [eval3]
      constructor
      · rintro ⟨u,v,w,hu,hv,hw,h⟩
        exact monoApp (monoApp hu hw) (monoApp hv hw) h
      · rintro ⟨t,ht,p,hp,ha⟩
        have H (i) (hi : i ∈ t) : ∃ q : Finset ℕ, ↑q ⊆ c ∧ edge q i ∈ b := ht hi
        choose q hq hb using H
        let v := t.attach.image (fun (i : {j // j ∈ t}) => edge (q i.val i.property) i.val)
        let w := p ∪ t.attach.biUnion (fun i => q i i.property)
        refine ⟨{edge p (edge t n)},v,w,by simpa,?_,?_,t,?_,p,?_,by simp⟩
        · intro x hx
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
          exact hb _ _
        · intro x hx
          rcases Finset.mem_union.mp hx with h|h
          · exact hp h
          · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
            exact hq _ _ hi
        · intro i hi
          refine ⟨q i hi,?_,Finset.mem_image.mpr ⟨⟨i,hi⟩,by simp,rfl⟩⟩
          intro x hx
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨i,hi⟩,by simp,hx⟩)
        · exact Finset.subset_union_left
  · refine ⟨lam (fun u => ↑u), ?_⟩
    intro X n
    have idn (a : A) : app (lam fun u => ↑u) a = a := by
      ext i
      rw [beta]
      constructor
      · rintro ⟨u,hu,h⟩
        exact hu h
      · intro h
        exact ⟨{i},by simpa,by simp⟩
    rw [idn]
    ext i
    constructor
    · rintro ⟨u,hu,m,h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Encodable.encode_injective h)
      have eq : m = n := hu (by simp : m ∈ ({m} : Finset ℕ))
      subst m
      split_ifs <;> simp_all
    · intro h
      refine ⟨{n},by simp,n,?_⟩
      split_ifs at * <;> simp_all
