# Strict one-third census

**[Structural census and mathematical reductions (research note)](CENSUS.md)** — four infinite families, six candidate exceptional cores, exact rook and cycle bounds, and the 35/36 switching connection.

Complete ordinary EPPA census through order 37, with a separately labelled partial order-38 scan.
The maximum is over all inclusion-maximal EPPA selections, not just the existence of some smaller selection. All comparisons use 3 mu > n and 2 mu < n.
Complement pairs are counted once; self-complementary graphs also count once. No classification or minimal-obstacle sidecars are required.

## Counts by order

| Order | Covered graphs | Strict band | Connected and co-connected | Primitive among these | Exactly one-third |
|---|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 | 0 | 0 |
| 2 | 2 | 0 | 0 | 0 | 0 |
| 3 | 2 | 0 | 0 | 0 | 0 |
| 4 | 4 | 0 | 0 | 0 | 0 |
| 5 | 3 | 0 | 0 | 0 | 0 |
| 6 | 8 | 0 | 0 | 0 | 0 |
| 7 | 4 | 2 | 2 | 2 | 0 |
| 8 | 14 | 2 | 2 | 0 | 0 |
| 9 | 9 | 0 | 0 | 0 | 4 |
| 10 | 22 | 0 | 0 | 0 | 0 |
| 11 | 8 | 0 | 0 | 0 | 0 |
| 12 | 74 | 0 | 0 | 0 | 32 |
| 13 | 14 | 0 | 0 | 0 | 0 |
| 14 | 56 | 2 | 2 | 0 | 0 |
| 15 | 48 | 4 | 2 | 0 | 20 |
| 16 | 286 | 0 | 0 | 0 | 0 |
| 17 | 36 | 0 | 0 | 0 | 0 |
| 18 | 380 | 0 | 0 | 0 | 38 |
| 19 | 60 | 0 | 0 | 0 | 0 |
| 20 | 1,214 | 8 | 4 | 0 | 0 |
| 21 | 240 | 0 | 0 | 0 | 2 |
| 22 | 816 | 0 | 0 | 0 | 0 |
| 23 | 188 | 0 | 0 | 0 | 0 |
| 24 | 15,506 | 0 | 0 | 0 | 38 |
| 25 | 464 | 6 | 4 | 2 | 0 |
| 26 | 4,236 | 0 | 0 | 0 | 0 |
| 27 | 1,434 | 0 | 0 | 0 | 28 |
| 28 | 25,850 | 0 | 0 | 0 | 0 |
| 29 | 1,182 | 0 | 0 | 0 | 0 |
| 30 | 46,308 | 8 | 4 | 0 | 38 |
| 31 | 2,192 | 0 | 0 | 0 | 0 |
| 32 | 677,402 | 0 | 0 | 0 | 0 |
| 33 | 6,768 | 0 | 0 | 0 | 2 |
| 34 | 132,580 | 0 | 0 | 0 | 0 |
| 35 | 11,150 | 6 | 4 | 2 | 0 |
| 36 | 1,963,202 | 2 | 2 | 2 | 68 |
| 37 | 14,602 | 0 | 0 | 0 | 0 |
| 38 (partial) | 131,072 | 0 | 0 | 0 | 0 |

## Structural census

Complete-order complement classes: **20**; partial-order complement classes: **0**.
Exact component and twin reductions were checked against smaller complete census records. Relation-table products are exact isomorphism identifications, not yet universal parameter theorems. Block profiles give all invariant systems, regular cross-block valencies, matching alignment/holonomy, and the maximum-selection intersection sizes in census.json.
A residual case is unclassified, not a proved sporadic. Primitive graphs may belong to infinite primitive families.

### 2-point fibres (1 complement classes)

| H (exact graph link) | n | d | mu | Structure |
|---|---:|---:|---:|---|
| [C8](https://janhubicka.github.io/EPPA-III/?host=G%3Fqa%60_) ([complement](https://janhubicka.github.io/EPPA-III/?host=GUzvrw)) | 8 | 2 | 3 | 2-point fibres; 4×2, 2×4 |

### disjoint copies (7 complement classes)

| H (exact graph link) | n | d | mu | Structure |
|---|---:|---:|---:|---|
| [disjoint copies ×3 of C5](https://janhubicka.github.io/EPPA-III/?host=NoCO%3FCA%3FO%40%60%3F%40%40O%3FC%3FG) ([complement](https://janhubicka.github.io/EPPA-III/?host=Nv~v~~%7D~Vx%7C%5Ex~V~f~w)) | 15 | 2 | 6 | disjoint copies; max(5, 3*2) |
| [disjoint copies ×4 of C5](https://janhubicka.github.io/EPPA-III/?host=SoCO%3FCA%3F%3F%3F_A%3FA%3F%40_G%3F%40%40A%3F%3FC%3FI%3F%3F%40%3F%3FC) ([complement](https://janhubicka.github.io/EPPA-III/?host=Sv~v~~%7D~~~~%7D~y~x~j~x~y~~f~y~~x~~%7B)) | 20 | 2 | 8 | disjoint copies; max(5, 4*2) |
| [disjoint copies ×2 of Triangular graph T5](https://janhubicka.github.io/EPPA-III/?host=S~qkw%3F%40%3FWB_K%3FT%3FR_Eo%40Z%3FE%7Ck%3FAs%3FHk%3FK) ([complement](https://janhubicka.github.io/EPPA-III/?host=Ss~~vrs%7CFd%5DJ%7BW%7Bch~y%5E%7DJ~w%5E~W~~%40%5E%7Dc)) | 20 | 6 | 8 | disjoint copies; max(6, 2*4) |
| [disjoint copies ×5 of C5](https://janhubicka.github.io/EPPA-III/?host=XoCO%3FCA%3F%3F%3F_A%3F%3F%3F%3F_%3FO%3FA%3F%3FK%3FG%3F%3FGGA%3F%3F%3F_%40A%3F%3F%3FG%3F%3Fg%3F%3F%3FG%3F%3F%40) ([complement](https://janhubicka.github.io/EPPA-III/?host=Xv~v~~%7D~~~~%7D~~~~~~v~y~~N~j~~N~y~~%7B~~y~~~N~~j~~~N~~~)) | 25 | 2 | 10 | disjoint copies; max(5, 5*2) |
| [disjoint copies ×6 of C5](https://janhubicka.github.io/EPPA-III/?host=%5DoCO%3FCA%3F%3F%3F_A%3F%3F%3F%3F_%3FO%3F%3F%3F%3FC%3F%3FO%3F%3FO%3F%3FK%3F%40%3F%3F%3FGG%3FO%3F%3F%3F_%40%3FO%3F%3F%3FG%3F%3F%60%3F%3F%3F%3FG%3F%3F%40O%3F%3F%3F%3F_%3F%3F%3FG) ([complement](https://janhubicka.github.io/EPPA-III/?host=%5Dv~v~~%7D~~~~%7D~~~~~~v~~~~~~~v~~V~~N~%7C%5E~~N~~V~~%7B~~~V~~~N~~%7C%5E~~~N~~~V~~~%7B~~~~w)) | 30 | 2 | 12 | disjoint copies; max(5, 6*2) |
| [disjoint copies ×3 of Triangular graph T5](https://janhubicka.github.io/EPPA-III/?host=%5D~qkw%3F%40%3FWB_K%3FT%3FR_%3F%3F%3F%40%3F%3FK%3F%3Fw%3F%40_%3F%40S%3F%3Ff%3F%3FEo%3F%3Fl_%3F%40n%3FL_%3F%3FJO%3F_BW%3FZW%3F%3F%3FU_%3F%3FCu%3F%3F%3FW) ([complement](https://janhubicka.github.io/EPPA-III/?host=%5Ds~~vr~~~~%5E%7B~s~s%5ExV%7DJ~pb~HNh~~h~zq~%7D%7B%5E~%5Eb~%7B%5DV~hR~~~R~~~D~~~o~~~zF~~~_n~~%7CG)) | 30 | 6 | 12 | disjoint copies; max(6, 3*4) |
| [disjoint copies ×7 of C5](https://janhubicka.github.io/EPPA-III/?host=boCO%3FCA%3F%3F%3F_A%3F%3F%3F%3F_%3FO%3F%3F%3F%3FC%3F%3FO%3F%3F%3F%3F%3FC%3F%3FA%3F%3F%3FO%3F%3F%40_%3F%40%3F%3F%3F%40%40%3F%3FO%3F%3F%3FC%3FG%3FO%3F%3F%3F%40%3F%3FC%40%3F%3F%3F%3F%40%3F%3F%3FGO%3F%3F%3F%3FC%3F%3F%3F%40O%3F%3F%3F%3F%40%3F%3F%3F%3F%3F_) ([complement](https://janhubicka.github.io/EPPA-III/?host=bv~v~~%7D~~~~%7D~~~~~~v~~~~~~~v~~~~~~~~%7D~~~V~~x~~%7C%5E~~x~~~V~~~f~~~V~~~x~~~%7C%5E~~~x~~~~V~~~~f~~~~V~~~~x~~~~~_)) | 35 | 2 | 14 | disjoint copies; max(5, 7*2) |

### primitive (4 complement classes)

| H (exact graph link) | n | d | mu | Structure |
|---|---:|---:|---:|---|
| [C7](https://janhubicka.github.io/EPPA-III/?host=FCp%60_) ([complement](https://janhubicka.github.io/EPPA-III/?host=FUzro)) | 7 | 2 | 3 | primitive |
| [Rook graph R5](https://janhubicka.github.io/EPPA-III/?host=X~%7DCKMFPACgJONHCAaGWbGaO%60DH%40EWcPOIGXCPHO%60DE%60GaeAGcj) ([complement](https://janhubicka.github.io/EPPA-III/?host=X~zUUNrzU%7BVwkvjZRudLve%5Dxe~ir~bez%7Clm%7DVlvb%7DFrf~bMN%7Dxb)) | 25 | 8 | 11 | primitive |
| [Complement of Johnson J(7,3) distance 2](https://janhubicka.github.io/EPPA-III/?host=b~~EMMcglBqcbHcdQHkSeaQlaUjA%5DjHB%7CS%5BXQjLARiShb%5BNSirKS%5Bkie%5BbN%40%5BYTSJTLKSjb%60FxkTcj%60ieW%5CSZ%5DEccFkJQSgzQecR_) ([complement](https://janhubicka.github.io/EPPA-III/?host=b~~~~B%60w%5EBrKeXeFrB%7BNK%60xeEX%7BKryiihTQjTJQyhTjhYe%5BQsrXQjJFhTYRxeYehKqjIsqtLRXdddXxYXiYolJIqxJLIlPxXeiTN_)) | 35 | 16 | 16 | primitive |
| [SRG(36,15,6,6)](https://janhubicka.github.io/EPPA-III/?host=c~rMEEih%5CSSheUdhrKckpYi%40dSJTOBIgDXAeT_UYqDQIoIpKHXhKEeUeBQs%60%60JQpBKrKoKKrNGF%60f%60wE%5DWX%7BKrBKoBBNKKGF%60w%5D%40_Xw%5DWF) ([complement](https://janhubicka.github.io/EPPA-III/?host=c~~fMjRrUTw%3FlRkltetUZg%5EA%5Bl%5Bul%5BkxqNfH%5CRfRdjUleleYrejW%5E%7D%3FJdslYuifjTfpppNcuxHyazVXtTVi%7Bv_~FwJerm%5CGrvb%7BX_~%5DruW)) | 36 | 15 | 16 | primitive |

### remaining imprimitive (1 complement classes)

| H (exact graph link) | n | d | mu | Structure |
|---|---:|---:|---:|---|
| [Fano nonincidence graph](https://janhubicka.github.io/EPPA-III/?host=Ms_%3F%3F%40eTPeHWJOF_%3F) ([complement](https://janhubicka.github.io/EPPA-III/?host=M~~~~ATayrg~K~J%5E_)) | 14 | 4 | 5 | remaining imprimitive; 2×7 |

### twin blow-up (7 complement classes)

| H (exact graph link) | n | d | mu | Structure |
|---|---:|---:|---:|---|
| [twin blow-up ×3 of C5](https://janhubicka.github.io/EPPA-III/?host=NsaCB%60o%5B%3F%5E%60%7DB%7B%5E_No%3F) ([complement](https://janhubicka.github.io/EPPA-III/?host=N~~~FFbF%3Fwbb%3F~%3F~_%5Ew)) | 15 | 6 | 6 | twin blow-up; max(5, 3*2) |
| [twin blow-up ×2 of Triangular graph T5](https://janhubicka.github.io/EPPA-III/?host=S%7BeCN%7C_WJ%3FK%40EKEK_pwK%5EEB%3FWKGL_WL_%5B) ([complement](https://janhubicka.github.io/EPPA-III/?host=S~z%5DEA~htMRZeu%5E~k~BNoUxlZepw%7Cxw%7Cw)) | 20 | 7 | 8 | twin blow-up; max(6, 2*4) |
| [twin blow-up ×4 of C5](https://janhubicka.github.io/EPPA-III/?host=SsaCCA%3F%5DBoN%3F%5D%3F%40~_~oN%7B%40~%60~_B~%3FB~%3F%3F) ([complement](https://janhubicka.github.io/EPPA-III/?host=S~~~~~o%7BN%60%7DFBoBo%60wW%5DF%3FN%7B%3F~w%40~w%40~%7B)) | 20 | 8 | 8 | twin blow-up; max(5, 4*2) |
| [twin blow-up ×5 of C5](https://janhubicka.github.io/EPPA-III/?host=XsaCCA%3F_C%3FN_%5E%3F%5E%3FN_Bw%3F%3F~%7BB~oF~_F~_B~o%5E%7D%3FB~o%3FN~%3F%3F%5E%7D%3F%3F) ([complement](https://janhubicka.github.io/EPPA-III/?host=X~~~~~~~~o%5E%40%7DB%7DB~%40wN_%40%7BCFoWN_wN_%7B%3FN~%3FB~w%3F%5E~_%40~~%3FB~~)) | 25 | 10 | 10 | twin blow-up; max(5, 5*2) |
| [twin blow-up ×3 of Triangular graph T5](https://janhubicka.github.io/EPPA-III/?host=%5D~aK%5BA%40_%5E~~~%5B%3F%5B%3Fm%3FZ_%3F%5B%3FDo%3FW%5BF%3F%5BFCMBb%3F%5BFwB_~_MB~B_F%3FB_F%3F%60oB_WBf%3FF%3F%5Bw%3F%7B%40r_Bw) ([complement](https://janhubicka.github.io/EPPA-III/?host=%5D~ze%7Dz%3FoE%3FV~n%7Dg%7DS%5EDFofM%5D%5Bxsxrb~~%7C~~%7DW~%7BBF~_K%5E%7D%3FVNbfVNbfJfpr%60%7DB%7B~No%5Efw~%40%7D%5E_)) | 30 | 11 | 12 | twin blow-up; max(6, 3*4) |
| [twin blow-up ×6 of C5](https://janhubicka.github.io/EPPA-III/?host=%5DsaCCA%3F_C%3FO%3F_%3F%5E_NoB%7B%3F%5E_%40%7D%3FB%7B%3F%3FB~%7B%40~%7D%3F%5E~_B~%7B%3FN~o%3F%5E~_%5E~_%3FN~o%3FB~%7B%3F%3F%5E~_%3F%40~%7D%3F%3F%3F) ([complement](https://janhubicka.github.io/EPPA-III/?host=%5D~~~~~~~~~~~~%3F~%3F~_%5EwF~%3F~%7BBwFw%3FFwCB%7BB%3F~%3FwFwF_%5E_%5E%3F%3F~~%3F%3F~~_%3F%5E~w%3FF~~%3F%3F~~%7B%3FB~~w)) | 30 | 12 | 12 | twin blow-up; max(5, 6*2) |
| [twin blow-up ×7 of C5](https://janhubicka.github.io/EPPA-III/?host=bsaCCA%3F_C%3FO%3F_%3F_%3FO%3FB%7D%3F%5Eo%40~%3FB%7D%3FB%7D%3F%40~%3F%3F%5Eo%3F%3F%40~~_F~%7D%3FN~%7B%3FN~%7B%3FF~%7D%3F%40~~_%3FN~%7B%40~~_%3FB~~%3F%3FB~~%3F%3F%40~~_%3F%3F%5E~w%3F%3FB~~%3F%3F%3F%3F) ([complement](https://janhubicka.github.io/EPPA-III/?host=b~~~~~~~~~~~~~~~~oF%7B%40~_N%7D%3F~%7B%40~%7B%40~%7D%3F~%3F%5Eo%3FB%7D%3F_NwB%3F%5EoF%3F%5EoF_NwBwB%7D%3F~%3F%3FN~%7B%3F%3F~~w%3F%40~~w%3F%40~~%7B%3F%3F~~~%3F%3FN~~w%3F%40~~~_)) | 35 | 14 | 14 | twin blow-up; max(5, 7*2) |

## Completeness limitations

The finite census is exhaustive for the specified orders. Infinite-family recognition is a separate mathematical problem. Exact models establish membership, not automatic EPPA for all parameters. Missing orders and unexamined order-38 graphs cannot be treated as negatives. The exactly-one-third boundary is counted separately and not classified in this report.
