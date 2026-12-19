import OMAStatements.S_mo_204480
import Mathlib
private abbrev E := Function.End ℕ
private def a : E := fun n => 2*n
private def b : E := fun n => n/2
private def c : E := fun n => if n%2=0 then 0 else n/2
private def f : E := fun n => 2*n+1
private def S : Submonoid E := Submonoid.closure ({a,b,c,f} : Set E)
private def A : S := ⟨a, Submonoid.subset_closure (by simp)⟩
private def B : S := ⟨b, Submonoid.subset_closure (by simp)⟩
private def C : S := ⟨c, Submonoid.subset_closure (by simp)⟩
private def F : S := ⟨f, Submonoid.subset_closure (by simp)⟩
private theorem ba : B*A=1 := by apply Subtype.ext; funext n; change 2*n/2=n; omega
private theorem cf : C*F=1 := by apply Subtype.ext; funext n; change (if (2*n+1)%2=0 then 0 else (2*n+1)/2)=n; split <;> omega
private theorem absorb (d : S) : (C*A)*d=C*A := by apply Subtype.ext; funext n; change (if (2*(d.val n))%2=0 then 0 else _)= (if (2*n)%2=0 then 0 else _); simp
theorem OMA.solution : type_of% @OMA.S_mo_204480.main := by
 have hcnt : Set.Countable ({a,b,c,f} : Set E) := by simp
 letI := hcnt.to_subtype
 have hc : Countable S := by
   unfold S
   rw [Submonoid.closure_eq_mrange]
   exact (Set.countable_range _).to_subtype
 refine ⟨S, inferInstance, hc, ⟨A, ?_⟩, ?_⟩
 · intro h
   obtain ⟨u,hu⟩ := h
   have he := u.mul_inv
   rw [hu] at he
   have hh := congrArg (fun x : S => x.val 1) he
   change 2*_ = 1 at hh
   omega
 · intro G _ V _ _ _ ρ g d
   let r : S →* Module.End ℝ V := ρ.comp (MonoidHom.inr G S)
   have hba : r B * r A = 1 := by rw [← map_mul, ba, map_one]
   have hcf : r C * r F = 1 := by rw [← map_mul, cf, map_one]
   have h := congrArg r (absorb d)
   simp only [map_mul] at h
   have hfc := mul_eq_one_comm.mp hcf
   have hd : r d = 1 := calc
    r d = (r B * r F) * ((r C * r A) * r d) := by simp only [mul_assoc, ← mul_assoc (r F) (r C), hfc, one_mul, ← mul_assoc (r B) (r A), hba]
    _ = 1 := by rw [h]; simp only [mul_assoc, ← mul_assoc (r F) (r C), hfc, one_mul, hba]
   change ρ (1,d) = 1 at hd
   calc ρ (g,d) = ρ ((g,1)*(1,d)) := by simp
        _ = _ := by rw [map_mul, hd, mul_one]
