import OMAReductions.R_oeis_a025482_R1
import Mathlib

namespace OMA.A025482aux

open OMA.S_oeis_a025482

theorem v0 : a 0 = 0 := by rw [a]

theorem v1 : a 1 = 1 := by
  rw [a]
  norm_num [v0]

theorem v2 : a 2 = 2 := by
  rw [a]
  norm_num [v1]

theorem v3 : a 3 = 3 := by
  rw [a]
  norm_num [v2, v1]

theorem v4 : a 4 = 4 := by
  rw [a]
  norm_num [v3]

theorem v5 : a 5 = 5 := by
  rw [a]
  norm_num [v4]

theorem v6 : a 6 = 6 := by
  rw [a]
  norm_num [v5, v2]

theorem v7 : a 7 = 7 := by
  rw [a]
  norm_num [v6]

theorem v8 : a 8 = 8 := by
  rw [a]
  norm_num [v7]

theorem v9 : a 9 = 1 := by
  rw [a]
  norm_num [v8, v3]

theorem v10 : a 10 = 2 := by
  rw [a]
  norm_num [v9]

theorem v11 : a 11 = 3 := by
  rw [a]
  norm_num [v10]

theorem v12 : a 12 = 4 := by
  rw [a]
  norm_num [v11, v4]

theorem v13 : a 13 = 5 := by
  rw [a]
  norm_num [v12]

theorem v14 : a 14 = 6 := by
  rw [a]
  norm_num [v13]

theorem v15 : a 15 = 7 := by
  rw [a]
  norm_num [v14, v5]

theorem v16 : a 16 = 8 := by
  rw [a]
  norm_num [v15]

theorem v17 : a 17 = 9 := by
  rw [a]
  norm_num [v16]

theorem v18 : a 18 = 2 := by
  rw [a]
  norm_num [v17, v6]

theorem v19 : a 19 = 3 := by
  rw [a]
  norm_num [v18]

theorem v20 : a 20 = 4 := by
  rw [a]
  norm_num [v19]

theorem v21 : a 21 = 5 := by
  rw [a]
  norm_num [v20, v7]

theorem v22 : a 22 = 6 := by
  rw [a]
  norm_num [v21]

theorem v23 : a 23 = 7 := by
  rw [a]
  norm_num [v22]

theorem v24 : a 24 = 8 := by
  rw [a]
  norm_num [v23, v8]

theorem v25 : a 25 = 9 := by
  rw [a]
  norm_num [v24]

theorem v26 : a 26 = 10 := by
  rw [a]
  norm_num [v25]

theorem v27 : a 27 = 11 := by
  rw [a]
  norm_num [v26, v9]

theorem v28 : a 28 = 12 := by
  rw [a]
  norm_num [v27]

theorem v29 : a 29 = 13 := by
  rw [a]
  norm_num [v28]

theorem v30 : a 30 = 14 := by
  rw [a]
  norm_num [v29, v10]

theorem v31 : a 31 = 15 := by
  rw [a]
  norm_num [v30]

theorem v32 : a 32 = 16 := by
  rw [a]
  norm_num [v31]

theorem v33 : a 33 = 1 := by
  rw [a]
  norm_num [v32, v11]

theorem v34 : a 34 = 2 := by
  rw [a]
  norm_num [v33]

theorem v35 : a 35 = 3 := by
  rw [a]
  norm_num [v34]

theorem v36 : a 36 = 4 := by
  rw [a]
  norm_num [v35, v12]

theorem v37 : a 37 = 5 := by
  rw [a]
  norm_num [v36]

theorem v38 : a 38 = 6 := by
  rw [a]
  norm_num [v37]

theorem v39 : a 39 = 7 := by
  rw [a]
  norm_num [v38, v13]

theorem v40 : a 40 = 8 := by
  rw [a]
  norm_num [v39]

theorem v41 : a 41 = 9 := by
  rw [a]
  norm_num [v40]

theorem v42 : a 42 = 2 := by
  rw [a]
  norm_num [v41, v14]

theorem v43 : a 43 = 3 := by
  rw [a]
  norm_num [v42]

theorem v44 : a 44 = 4 := by
  rw [a]
  norm_num [v43]

theorem v45 : a 45 = 5 := by
  rw [a]
  norm_num [v44, v15]

theorem v46 : a 46 = 6 := by
  rw [a]
  norm_num [v45]

theorem v47 : a 47 = 7 := by
  rw [a]
  norm_num [v46]

theorem v48 : a 48 = 8 := by
  rw [a]
  norm_num [v47, v16]

theorem v49 : a 49 = 9 := by
  rw [a]
  norm_num [v48]

theorem v50 : a 50 = 10 := by
  rw [a]
  norm_num [v49]

theorem v51 : a 51 = 3 := by
  rw [a]
  norm_num [v50, v17]

theorem v52 : a 52 = 4 := by
  rw [a]
  norm_num [v51]

theorem v53 : a 53 = 5 := by
  rw [a]
  norm_num [v52]

theorem v54 : a 54 = 6 := by
  rw [a]
  norm_num [v53, v18]

theorem v55 : a 55 = 7 := by
  rw [a]
  norm_num [v54]

theorem v56 : a 56 = 8 := by
  rw [a]
  norm_num [v55]

theorem v57 : a 57 = 1 := by
  rw [a]
  norm_num [v56, v19]

theorem v58 : a 58 = 2 := by
  rw [a]
  norm_num [v57]

theorem v59 : a 59 = 3 := by
  rw [a]
  norm_num [v58]

theorem v60 : a 60 = 4 := by
  rw [a]
  norm_num [v59, v20]

theorem v61 : a 61 = 5 := by
  rw [a]
  norm_num [v60]

theorem v62 : a 62 = 6 := by
  rw [a]
  norm_num [v61]

theorem v63 : a 63 = 7 := by
  rw [a]
  norm_num [v62, v21]

theorem v64 : a 64 = 8 := by
  rw [a]
  norm_num [v63]

theorem v65 : a 65 = 9 := by
  rw [a]
  norm_num [v64]

theorem v66 : a 66 = 2 := by
  rw [a]
  norm_num [v65, v22]

theorem v67 : a 67 = 3 := by
  rw [a]
  norm_num [v66]

theorem v68 : a 68 = 4 := by
  rw [a]
  norm_num [v67]

theorem v69 : a 69 = 5 := by
  rw [a]
  norm_num [v68, v23]

theorem v70 : a 70 = 6 := by
  rw [a]
  norm_num [v69]

theorem v71 : a 71 = 7 := by
  rw [a]
  norm_num [v70]

theorem v72 : a 72 = 8 := by
  rw [a]
  norm_num [v71, v24]

theorem v73 : a 73 = 9 := by
  rw [a]
  norm_num [v72]

theorem v74 : a 74 = 10 := by
  rw [a]
  norm_num [v73]

theorem v75 : a 75 = 3 := by
  rw [a]
  norm_num [v74, v25]

theorem v76 : a 76 = 4 := by
  rw [a]
  norm_num [v75]

theorem v77 : a 77 = 5 := by
  rw [a]
  norm_num [v76]

theorem v78 : a 78 = 6 := by
  rw [a]
  norm_num [v77, v26]

theorem v79 : a 79 = 7 := by
  rw [a]
  norm_num [v78]

theorem v80 : a 80 = 8 := by
  rw [a]
  norm_num [v79]

theorem v81 : a 81 = 9 := by
  rw [a]
  norm_num [v80, v27]

theorem v82 : a 82 = 10 := by
  rw [a]
  norm_num [v81]

theorem v83 : a 83 = 11 := by
  rw [a]
  norm_num [v82]

theorem v84 : a 84 = 4 := by
  rw [a]
  norm_num [v83, v28]

theorem v85 : a 85 = 5 := by
  rw [a]
  norm_num [v84]

theorem v86 : a 86 = 6 := by
  rw [a]
  norm_num [v85]

theorem v87 : a 87 = 7 := by
  rw [a]
  norm_num [v86, v29]

theorem v88 : a 88 = 8 := by
  rw [a]
  norm_num [v87]

theorem v89 : a 89 = 9 := by
  rw [a]
  norm_num [v88]

theorem v90 : a 90 = 10 := by
  rw [a]
  norm_num [v89, v30]

theorem v91 : a 91 = 11 := by
  rw [a]
  norm_num [v90]

theorem v92 : a 92 = 12 := by
  rw [a]
  norm_num [v91]

theorem v93 : a 93 = 5 := by
  rw [a]
  norm_num [v92, v31]

theorem v94 : a 94 = 6 := by
  rw [a]
  norm_num [v93]

theorem v95 : a 95 = 7 := by
  rw [a]
  norm_num [v94]

theorem v96 : a 96 = 8 := by
  rw [a]
  norm_num [v95, v32]

theorem v97 : a 97 = 9 := by
  rw [a]
  norm_num [v96]

theorem v98 : a 98 = 10 := by
  rw [a]
  norm_num [v97]

theorem v99 : a 99 = 11 := by
  rw [a]
  norm_num [v98, v33]

theorem v100 : a 100 = 12 := by
  rw [a]
  norm_num [v99]

theorem v101 : a 101 = 13 := by
  rw [a]
  norm_num [v100]

theorem v102 : a 102 = 14 := by
  rw [a]
  norm_num [v101, v34]

theorem v103 : a 103 = 15 := by
  rw [a]
  norm_num [v102]

theorem v104 : a 104 = 16 := by
  rw [a]
  norm_num [v103]

theorem v105 : a 105 = 1 := by
  rw [a]
  norm_num [v104, v35]

theorem v106 : a 106 = 2 := by
  rw [a]
  norm_num [v105]

theorem v107 : a 107 = 3 := by
  rw [a]
  norm_num [v106]

theorem v108 : a 108 = 4 := by
  rw [a]
  norm_num [v107, v36]

theorem v109 : a 109 = 5 := by
  rw [a]
  norm_num [v108]

theorem v110 : a 110 = 6 := by
  rw [a]
  norm_num [v109]

theorem v111 : a 111 = 7 := by
  rw [a]
  norm_num [v110, v37]

theorem v112 : a 112 = 8 := by
  rw [a]
  norm_num [v111]

theorem v113 : a 113 = 9 := by
  rw [a]
  norm_num [v112]

theorem v114 : a 114 = 2 := by
  rw [a]
  norm_num [v113, v38]

theorem v115 : a 115 = 3 := by
  rw [a]
  norm_num [v114]

theorem v116 : a 116 = 4 := by
  rw [a]
  norm_num [v115]

theorem v117 : a 117 = 5 := by
  rw [a]
  norm_num [v116, v39]

theorem v118 : a 118 = 6 := by
  rw [a]
  norm_num [v117]

theorem v119 : a 119 = 7 := by
  rw [a]
  norm_num [v118]

theorem v120 : a 120 = 8 := by
  rw [a]
  norm_num [v119, v40]

theorem v121 : a 121 = 9 := by
  rw [a]
  norm_num [v120]

theorem v122 : a 122 = 10 := by
  rw [a]
  norm_num [v121]

theorem v123 : a 123 = 3 := by
  rw [a]
  norm_num [v122, v41]

theorem v124 : a 124 = 4 := by
  rw [a]
  norm_num [v123]

theorem v125 : a 125 = 5 := by
  rw [a]
  norm_num [v124]

theorem v126 : a 126 = 6 := by
  rw [a]
  norm_num [v125, v42]

theorem v127 : a 127 = 7 := by
  rw [a]
  norm_num [v126]

theorem v128 : a 128 = 8 := by
  rw [a]
  norm_num [v127]

theorem v129 : a 129 = 1 := by
  rw [a]
  norm_num [v128, v43]

theorem v130 : a 130 = 2 := by
  rw [a]
  norm_num [v129]

theorem v131 : a 131 = 3 := by
  rw [a]
  norm_num [v130]

theorem v132 : a 132 = 4 := by
  rw [a]
  norm_num [v131, v44]

theorem v133 : a 133 = 5 := by
  rw [a]
  norm_num [v132]

theorem v134 : a 134 = 6 := by
  rw [a]
  norm_num [v133]

theorem v135 : a 135 = 7 := by
  rw [a]
  norm_num [v134, v45]

theorem v136 : a 136 = 8 := by
  rw [a]
  norm_num [v135]

theorem v137 : a 137 = 9 := by
  rw [a]
  norm_num [v136]

theorem v138 : a 138 = 2 := by
  rw [a]
  norm_num [v137, v46]

theorem v139 : a 139 = 3 := by
  rw [a]
  norm_num [v138]

theorem v140 : a 140 = 4 := by
  rw [a]
  norm_num [v139]

theorem v141 : a 141 = 5 := by
  rw [a]
  norm_num [v140, v47]

theorem v142 : a 142 = 6 := by
  rw [a]
  norm_num [v141]

theorem v143 : a 143 = 7 := by
  rw [a]
  norm_num [v142]

theorem v144 : a 144 = 8 := by
  rw [a]
  norm_num [v143, v48]

theorem v145 : a 145 = 9 := by
  rw [a]
  norm_num [v144]

theorem v146 : a 146 = 10 := by
  rw [a]
  norm_num [v145]

theorem v147 : a 147 = 3 := by
  rw [a]
  norm_num [v146, v49]

theorem v148 : a 148 = 4 := by
  rw [a]
  norm_num [v147]

theorem v149 : a 149 = 5 := by
  rw [a]
  norm_num [v148]

theorem v150 : a 150 = 6 := by
  rw [a]
  norm_num [v149, v50]

theorem v151 : a 151 = 7 := by
  rw [a]
  norm_num [v150]

theorem v152 : a 152 = 8 := by
  rw [a]
  norm_num [v151]

theorem v153 : a 153 = 1 := by
  rw [a]
  norm_num [v152, v51]

theorem v154 : a 154 = 2 := by
  rw [a]
  norm_num [v153]

theorem v155 : a 155 = 3 := by
  rw [a]
  norm_num [v154]

theorem v156 : a 156 = 4 := by
  rw [a]
  norm_num [v155, v52]

theorem v157 : a 157 = 5 := by
  rw [a]
  norm_num [v156]

theorem v158 : a 158 = 6 := by
  rw [a]
  norm_num [v157]

theorem v159 : a 159 = 7 := by
  rw [a]
  norm_num [v158, v53]

theorem v160 : a 160 = 8 := by
  rw [a]
  norm_num [v159]

theorem v161 : a 161 = 9 := by
  rw [a]
  norm_num [v160]

theorem v162 : a 162 = 2 := by
  rw [a]
  norm_num [v161, v54]

theorem v163 : a 163 = 3 := by
  rw [a]
  norm_num [v162]

theorem v164 : a 164 = 4 := by
  rw [a]
  norm_num [v163]

theorem v165 : a 165 = 5 := by
  rw [a]
  norm_num [v164, v55]

theorem v166 : a 166 = 6 := by
  rw [a]
  norm_num [v165]

theorem v167 : a 167 = 7 := by
  rw [a]
  norm_num [v166]

theorem v168 : a 168 = 8 := by
  rw [a]
  norm_num [v167, v56]

theorem v169 : a 169 = 9 := by
  rw [a]
  norm_num [v168]

theorem v170 : a 170 = 10 := by
  rw [a]
  norm_num [v169]

theorem v171 : a 171 = 11 := by
  rw [a]
  norm_num [v170, v57]

theorem v172 : a 172 = 12 := by
  rw [a]
  norm_num [v171]

theorem v173 : a 173 = 13 := by
  rw [a]
  norm_num [v172]

theorem v174 : a 174 = 14 := by
  rw [a]
  norm_num [v173, v58]

theorem v175 : a 175 = 15 := by
  rw [a]
  norm_num [v174]

theorem v176 : a 176 = 16 := by
  rw [a]
  norm_num [v175]

theorem v177 : a 177 = 1 := by
  rw [a]
  norm_num [v176, v59]

theorem v178 : a 178 = 2 := by
  rw [a]
  norm_num [v177]

theorem v179 : a 179 = 3 := by
  rw [a]
  norm_num [v178]

theorem v180 : a 180 = 4 := by
  rw [a]
  norm_num [v179, v60]

theorem v181 : a 181 = 5 := by
  rw [a]
  norm_num [v180]

theorem v182 : a 182 = 6 := by
  rw [a]
  norm_num [v181]

theorem v183 : a 183 = 7 := by
  rw [a]
  norm_num [v182, v61]

theorem v184 : a 184 = 8 := by
  rw [a]
  norm_num [v183]

theorem v185 : a 185 = 9 := by
  rw [a]
  norm_num [v184]

theorem v186 : a 186 = 2 := by
  rw [a]
  norm_num [v185, v62]

theorem v187 : a 187 = 3 := by
  rw [a]
  norm_num [v186]

theorem v188 : a 188 = 4 := by
  rw [a]
  norm_num [v187]

theorem v189 : a 189 = 5 := by
  rw [a]
  norm_num [v188, v63]

theorem v190 : a 190 = 6 := by
  rw [a]
  norm_num [v189]

theorem v191 : a 191 = 7 := by
  rw [a]
  norm_num [v190]

theorem v192 : a 192 = 8 := by
  rw [a]
  norm_num [v191, v64]

theorem v193 : a 193 = 9 := by
  rw [a]
  norm_num [v192]

theorem v194 : a 194 = 10 := by
  rw [a]
  norm_num [v193]

theorem v195 : a 195 = 3 := by
  rw [a]
  norm_num [v194, v65]

theorem v196 : a 196 = 4 := by
  rw [a]
  norm_num [v195]

theorem v197 : a 197 = 5 := by
  rw [a]
  norm_num [v196]

theorem v198 : a 198 = 6 := by
  rw [a]
  norm_num [v197, v66]

theorem v199 : a 199 = 7 := by
  rw [a]
  norm_num [v198]

theorem v200 : a 200 = 8 := by
  rw [a]
  norm_num [v199]

theorem v201 : a 201 = 1 := by
  rw [a]
  norm_num [v200, v67]

theorem v202 : a 202 = 2 := by
  rw [a]
  norm_num [v201]

theorem v203 : a 203 = 3 := by
  rw [a]
  norm_num [v202]

theorem v204 : a 204 = 4 := by
  rw [a]
  norm_num [v203, v68]

theorem v205 : a 205 = 5 := by
  rw [a]
  norm_num [v204]

theorem v206 : a 206 = 6 := by
  rw [a]
  norm_num [v205]

theorem v207 : a 207 = 7 := by
  rw [a]
  norm_num [v206, v69]

theorem v208 : a 208 = 8 := by
  rw [a]
  norm_num [v207]

theorem v209 : a 209 = 9 := by
  rw [a]
  norm_num [v208]

theorem v210 : a 210 = 2 := by
  rw [a]
  norm_num [v209, v70]

theorem v211 : a 211 = 3 := by
  rw [a]
  norm_num [v210]

theorem v212 : a 212 = 4 := by
  rw [a]
  norm_num [v211]

theorem v213 : a 213 = 5 := by
  rw [a]
  norm_num [v212, v71]

theorem v214 : a 214 = 6 := by
  rw [a]
  norm_num [v213]

theorem v215 : a 215 = 7 := by
  rw [a]
  norm_num [v214]

theorem v216 : a 216 = 8 := by
  rw [a]
  norm_num [v215, v72]

theorem v217 : a 217 = 9 := by
  rw [a]
  norm_num [v216]

theorem v218 : a 218 = 10 := by
  rw [a]
  norm_num [v217]

theorem v219 : a 219 = 3 := by
  rw [a]
  norm_num [v218, v73]

theorem v220 : a 220 = 4 := by
  rw [a]
  norm_num [v219]

theorem v221 : a 221 = 5 := by
  rw [a]
  norm_num [v220]

theorem v222 : a 222 = 6 := by
  rw [a]
  norm_num [v221, v74]

theorem v223 : a 223 = 7 := by
  rw [a]
  norm_num [v222]

theorem v224 : a 224 = 8 := by
  rw [a]
  norm_num [v223]

theorem v225 : a 225 = 1 := by
  rw [a]
  norm_num [v224, v75]

theorem v226 : a 226 = 2 := by
  rw [a]
  norm_num [v225]

theorem v227 : a 227 = 3 := by
  rw [a]
  norm_num [v226]

theorem v228 : a 228 = 4 := by
  rw [a]
  norm_num [v227, v76]

theorem v229 : a 229 = 5 := by
  rw [a]
  norm_num [v228]

theorem v230 : a 230 = 6 := by
  rw [a]
  norm_num [v229]

theorem v231 : a 231 = 7 := by
  rw [a]
  norm_num [v230, v77]

theorem v232 : a 232 = 8 := by
  rw [a]
  norm_num [v231]

theorem v233 : a 233 = 9 := by
  rw [a]
  norm_num [v232]

theorem v234 : a 234 = 2 := by
  rw [a]
  norm_num [v233, v78]

theorem v235 : a 235 = 3 := by
  rw [a]
  norm_num [v234]

theorem v236 : a 236 = 4 := by
  rw [a]
  norm_num [v235]

theorem v237 : a 237 = 5 := by
  rw [a]
  norm_num [v236, v79]

theorem v238 : a 238 = 6 := by
  rw [a]
  norm_num [v237]

theorem v239 : a 239 = 7 := by
  rw [a]
  norm_num [v238]

theorem v240 : a 240 = 8 := by
  rw [a]
  norm_num [v239, v80]

theorem v241 : a 241 = 9 := by
  rw [a]
  norm_num [v240]

theorem v242 : a 242 = 10 := by
  rw [a]
  norm_num [v241]

theorem v243 : a 243 = 3 := by
  rw [a]
  norm_num [v242, v81]

theorem v244 : a 244 = 4 := by
  rw [a]
  norm_num [v243]

theorem v245 : a 245 = 5 := by
  rw [a]
  norm_num [v244]

theorem v246 : a 246 = 6 := by
  rw [a]
  norm_num [v245, v82]

theorem v247 : a 247 = 7 := by
  rw [a]
  norm_num [v246]

theorem v248 : a 248 = 8 := by
  rw [a]
  norm_num [v247]

theorem v249 : a 249 = 9 := by
  rw [a]
  norm_num [v248, v83]

theorem v250 : a 250 = 10 := by
  rw [a]
  norm_num [v249]

theorem v251 : a 251 = 11 := by
  rw [a]
  norm_num [v250]

theorem v252 : a 252 = 12 := by
  rw [a]
  norm_num [v251, v84]

theorem v253 : a 253 = 13 := by
  rw [a]
  norm_num [v252]

theorem v254 : a 254 = 14 := by
  rw [a]
  norm_num [v253]

theorem v255 : a 255 = 15 := by
  rw [a]
  norm_num [v254, v85]

theorem v256 : a 256 = 16 := by
  rw [a]
  norm_num [v255]

theorem v257 : a 257 = 17 := by
  rw [a]
  norm_num [v256]

end OMA.A025482aux

theorem OMA.solution : OMA.R_oeis_a025482_R1.H1 := OMA.A025482aux.v257
