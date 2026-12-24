import OMAStatements.S_mo_196032
import Mathlib
open OMA.S_mo_196032 Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196032.main) := by
  rintro ⟨S, hS, hc⟩
  let u : C(Phase, ℝ) := ⟨fun p => (if p.2 then 1 else 0), (continuous_of_discreteTopology : Continuous (fun b : Bool => (if b then (1:ℝ) else 0))).comp continuous_snd⟩
  let f : Base → ℝ := fun x => u (S (x,true))
  have hf : Continuous f := (hc u).comp (continuous_id.prodMk continuous_const)
  let a : Base := ⟨1/4, by constructor <;> norm_num⟩
  let b : Base := ⟨3/4, by constructor <;> norm_num⟩
  have hta : (S (a,true)).2 = true := ((hS a).1 (by norm_num [a])).2
  have htb : (S (b,true)).2 = false := ((hS b).2 (by norm_num [b])).2
  have ha : f a = 1 := by simp [f,u,hta]
  have hb : f b = 0 := by simp [f,u,htb]
  have hr := isPreconnected_range hf
  have hm : (1/2 : ℝ) ∈ range f := hr.ordConnected.out ⟨b,hb⟩ ⟨a,ha⟩ (by constructor <;> norm_num)
  obtain ⟨x,hx⟩ := hm
  change (if (S (x,true)).2 then (1:ℝ) else 0) = 1/2 at hx
  split at hx <;> norm_num at hx
