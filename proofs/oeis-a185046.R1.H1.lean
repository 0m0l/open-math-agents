import OMAReductions.R_oeis_a185046_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a185046_R1.H1 := by
  intro m h300
  interval_cases m
  · intro ho; exact absurd ho (by decide)
  · intro _ hc; exact absurd ⟨1, by norm_num⟩ hc
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 61, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨3, 11, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 59, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 167, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 1093, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨3, 7, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 1091, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨3, 5, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 53, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨3, 3, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨3, 2, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨11, 653, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ hc; exact absurd ⟨3, by norm_num⟩ hc
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 157, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 47, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨19, 3413, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨37, 25309, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨11, 647, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 43, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 151, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 41, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 149, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨37, 25303, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨11, 641, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 37, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨31, 14869, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨53, 74411, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨31, 14867, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 1069, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨23, 6053, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 31, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 139, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 29, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 137, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 1063, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨23, 6047, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 1061, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨19, 3391, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 23, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 131, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨421, 37309189, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨47, 51869, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 19, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 127, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 17, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨11, 619, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 1051, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨11, 617, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 13, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨43, 39703, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 11, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨11, 613, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨61, 113437, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨23, 6029, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 7, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨19, 3373, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 5, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 113, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 3, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨5, 2, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨53, 74377, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ hc; exact absurd ⟨5, by norm_num⟩ hc
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨17, 2393, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 107, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 1033, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨11, 599, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 1031, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 103, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨113, 721379, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 101, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨373, 25947487, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨11, 593, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨17, 2383, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 97, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨17, 2381, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨23, 6007, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 1021, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨11, 587, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 1019, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨67, 150301, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨29, 12113, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 89, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨37, 25243, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨47, 51827, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 1013, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨19, 3343, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨29, 12107, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 83, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 1009, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨347, 20890871, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨41, 34369, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 79, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨29, 12101, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨11, 571, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨73, 194413, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨11, 569, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨29, 12097, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 73, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨17, 2357, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 71, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 997, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨11, 563, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨89, 352381, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 67, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨17, 2351, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨19, 3323, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 991, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨11, 557, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨17, 2347, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 61, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨113, 721337, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 59, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨97, 456223, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨47, 51797, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 983, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨19, 3313, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨17, 2339, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 53, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨61, 113371, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨83, 285773, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 977, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨19, 3307, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨17, 2333, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 47, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨193, 3594403, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨59, 102563, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 971, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 43, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨113, 721319, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 41, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 967, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨191, 3483803, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨41, 34327, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 37, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨89, 352349, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨31, 14759, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨37, 25189, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨59, 102551, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨193, 3594389, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 31, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨41, 34319, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 29, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨37, 25183, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨11, 521, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨13, 953, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨43, 39607, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨17, 2309, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨7, 23, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
  · intro _ _; refine ⟨61, 113341, ?_, ?_, ?_⟩ <;> norm_num
  · intro ho; exact absurd ho (by decide)
