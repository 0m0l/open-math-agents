import OMAStatements.S_mo_408566
import Mathlib

namespace OMA.P408566

open OMA.S_mo_408566

theorem d_apply {G I : Type*} {V : I → Type*} [∀ i, AddCommGroup (V i)] {n : ℕ}
    (f : Co G (∀ i, V i) n) (x : Fin (n + 1) → G) (i : I) :
    d f x i = d (fun y => f y i) x := by
  simp only [d, Finset.sum_apply, Pi.smul_apply]

theorem d_eq {G I : Type*} {V : I → Type*} [∀ i, AddCommGroup (V i)] {n : ℕ}
    (f : Co G (∀ i, V i) n) (g : Co G (∀ i, V i) (n + 1)) :
    d f = g ↔ ∀ i, d (fun y => f y i) = fun x => g x i := by
  constructor
  · rintro rfl i
    funext x
    rw [d_apply]
  · intro h
    funext x i
    rw [d_apply, h i]

theorem good_iff {G I : Type*} {V : I → Type*} [Add G] [TopologicalSpace G]
    [∀ i, TopologicalSpace (V i)] (A : ∀ i, G → V i → V i) {n : ℕ} (f : Co G (∀ i, V i) n) :
    good (fun g v i => A i g (v i)) f ↔ ∀ i, good (A i) (fun x => f x i) := by
  constructor
  · intro hf i
    exact ⟨(continuous_apply i).comp hf.1, fun g x => congrFun (hf.2 g x) i⟩
  · intro h
    exact ⟨continuous_pi fun i => (h i).1, fun g x => funext fun i => (h i).2 g x⟩

end OMA.P408566

open OMA.S_mo_408566 OMA.P408566 in
theorem OMA.solution : type_of% @OMA.S_mo_408566.main := by
  intro p _ I V _ _ _ _ _ a ha finite_case n
  constructor
  · intro z hz hdz
    have hz' := (good_iff (fun i (g : ℤ) v => a i (.ofAdd (g : ℤ_[p])) v) z).mp hz
    have hdz' := (d_eq z 0).mp hdz
    have h := fun i => (finite_case i n).1 (fun x => z x i) (hz' i) (hdz' i)
    choose y hy hdy b hb hb0 hzb using h
    refine ⟨fun x i => y i x, ?_, ?_, fun x i => b i x, ?_, ?_, ?_⟩
    · exact (good_iff (fun i (g : ℤ_[p]) v => a i (.ofAdd g) v) _).mpr hy
    · exact (d_eq _ 0).mpr hdy
    · exact (good_iff (fun i (g : ℤ) v => a i (.ofAdd (g : ℤ_[p])) v) _).mpr hb
    · intro hn
      funext x i
      rw [hb0 i hn]
      rfl
    · symm
      refine (d_eq _ _).mpr fun i => ?_
      rw [← hzb i]
      rfl
  · intro y hy hdy hex
    obtain ⟨b, hb, hb0, hyb⟩ := hex
    have hy' := (good_iff (fun i (g : ℤ_[p]) v => a i (.ofAdd g) v) y).mp hy
    have hdy' := (d_eq y 0).mp hdy
    have hb' := (good_iff (fun i (g : ℤ) v => a i (.ofAdd (g : ℤ_[p])) v) b).mp hb
    have hyb' := (d_eq b _).mp hyb.symm
    have h := fun i => (finite_case i n).2 (fun x => y x i) (hy' i) (hdy' i)
      ⟨fun x => b x i, hb' i, fun hn => by rw [hb0 hn]; rfl, (hyb' i).symm⟩
    choose c hc hc0 hyc using h
    refine ⟨fun x i => c i x, ?_, ?_, ?_⟩
    · exact (good_iff (fun i (g : ℤ_[p]) v => a i (.ofAdd g) v) _).mpr hc
    · intro hn
      funext x i
      rw [hc0 i hn]
      rfl
    · symm
      refine (d_eq _ _).mpr fun i => ?_
      rw [← hyc i]
