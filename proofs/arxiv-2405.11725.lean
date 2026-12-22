import OMAStatements.S_arxiv_2405_11725
import Mathlib

open DihedralGroup OMA.S_arxiv_2405_11725
private abbrev T (n : ℕ) := DihedralGroup n × DihedralGroup n × DihedralGroup n
private def red (n : ℕ) : DihedralGroup 0 →* DihedralGroup n where
 toFun := fun x => match x with | r i => r (Int.cast (R := ZMod n) i) | sr i => sr (Int.cast (R := ZMod n) i)
 map_one' := by change r ((0 : ℤ) : ZMod n) = r 0; rw [Int.cast_zero]
 map_mul' := by rintro (i|i) (j|j) <;> simp only [r_mul_r, sr_mul_sr, sr_mul_r, r_mul_sr] <;> congr 1 <;> first | apply Int.cast_add | apply Int.cast_sub
private def R (n : ℕ) := (red n).prodMap ((red n).prodMap (red n))
private lemma compat (n : ℕ) (w : FreeGroup (Fin 2)) : R n (ψF 0 w) = ψF n w := by
 change ((R n).comp (ψF 0)) w = _
 apply DFunLike.congr_fun
 ext i <;> fin_cases i <;> simp [R, ψF, red] <;> first | exact Int.cast_one | exact Int.cast_zero | change ((-1 : ℤ) : ZMod n) = -1; norm_num
private def sign (n : ℕ) : DihedralGroup n →* DihedralGroup 1 where
 toFun := fun x => match x with | r _ => r 0 | sr _ => sr 0
 map_one' := rfl
 map_mul' := by rintro (i|i) (j|j) <;> simp
private def enc : DihedralGroup 1 × DihedralGroup 1 →* T 2 where
 toFun := fun (a,b) => (if a = 1 then 1 else ψF 2 (FreeGroup.of 1)) * (if b = 1 then 1 else ψF 2 (FreeGroup.of 0))
 map_one' := by simp
 map_mul' := by decide +revert
private def E (n : ℕ) : T n →* T 2 := enc.comp (((sign n).comp (MonoidHom.fst _ _)).prod ((sign n).comp ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))))
private lemma parity (n : ℕ) (w : FreeGroup (Fin 2)) : E n (ψF n w) = ψF 2 w := by
 change ((E n).comp (ψF n)) w = _
 apply DFunLike.congr_fun
 have hr (i : ZMod n) : sign n (r i) = 1 := rfl
 have hs (i : ZMod n) : sign n (sr i) = sr 0 := rfl
 ext i <;> fin_cases i <;> simp [E, enc, ψF, hr, hs, one_def, -r_zero]
private lemma coord (n : ℕ) (ho : Odd n) (x : DihedralGroup 0) (h2 : red 2 x = 1) : red n x = 1 ↔ red (2*n) x = 1 := by
 cases x with
 | sr i => simp [red, one_def, -r_zero]
 | r i =>
   simp [red,one_def,-r_zero] at h2 ⊢
   rw [ZMod.intCast_zmod_eq_zero_iff_dvd (i : ℤ) 2] at h2
   rw [ZMod.intCast_zmod_eq_zero_iff_dvd (i : ℤ) n, ZMod.intCast_zmod_eq_zero_iff_dvd (i : ℤ) (2*n)]
   push_cast at *
   obtain ⟨k,hk⟩ := ho
   have hc : IsCoprime (2 : ℤ) (n : ℤ) := by
     refine ⟨-(k : ℤ),1,?_⟩
     rw [hk]; push_cast; ring
   exact ⟨hc.mul_dvd h2, fun h => dvd_trans (dvd_mul_left _ _) h⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_11725.main := by
 intro n _ ho
 ext ⟨w,c⟩
 change ψF n w = 1 ↔ ψF (2*n) w = 1
 have aux (m : ℕ) (h : ψF m w = 1) : R 2 (ψF 0 w) = 1 := by rw [compat, ← parity m, h, map_one]
 rw [← compat n w, ← compat (2*n) w]
 constructor <;> intro h
 all_goals
   have h2 := aux _ ((compat _ w).symm.trans h)
   generalize ψF 0 w = t at h h2 ⊢
   rcases t with ⟨a,b,c'⟩
   simp [R, Prod.ext_iff] at h h2 ⊢
   first | exact ⟨(coord n ho a h2.1).mp h.1,(coord n ho b h2.2.1).mp h.2.1,(coord n ho c' h2.2.2).mp h.2.2⟩ | exact ⟨(coord n ho a h2.1).mpr h.1,(coord n ho b h2.2.1).mpr h.2.1,(coord n ho c' h2.2.2).mpr h.2.2⟩
