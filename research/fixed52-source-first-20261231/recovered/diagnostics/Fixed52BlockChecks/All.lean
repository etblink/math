import diagnostics.Fixed52BlockChecks.G000
import diagnostics.Fixed52BlockChecks.G008
import diagnostics.Fixed52BlockChecks.G016
import diagnostics.Fixed52BlockChecks.G024
import diagnostics.Fixed52BlockChecks.G032
import diagnostics.Fixed52BlockChecks.G040
import diagnostics.Fixed52BlockChecks.G048
import diagnostics.Fixed52BlockChecks.G056
import diagnostics.Fixed52BlockChecks.G064
import diagnostics.Fixed52BlockChecks.G072
import diagnostics.Fixed52BlockChecks.G080
import diagnostics.Fixed52BlockChecks.G088
import diagnostics.Fixed52BlockChecks.G096
import diagnostics.Fixed52BlockChecks.G104
import diagnostics.Fixed52BlockChecks.G112
import diagnostics.Fixed52BlockChecks.G120
import diagnostics.Fixed52BlockChecks.G128
import diagnostics.Fixed52BlockChecks.G136
import diagnostics.Fixed52BlockChecks.G144
import diagnostics.Fixed52BlockChecks.G152
import diagnostics.Fixed52BlockChecks.G160
import diagnostics.Fixed52BlockChecks.G168
import diagnostics.Fixed52BlockChecks.G176
import diagnostics.Fixed52BlockChecks.G184
import diagnostics.Fixed52BlockChecks.G192
import diagnostics.Fixed52BlockChecks.G200
import diagnostics.Fixed52BlockChecks.G208
import diagnostics.Fixed52BlockChecks.G216
import diagnostics.Fixed52BlockChecks.G224
import diagnostics.Fixed52BlockChecks.G232
import diagnostics.Fixed52BlockChecks.G240
import diagnostics.Fixed52BlockChecks.G248

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent.BlockChecks
open OAI.BFSSQuantum FCP.BFSSFixed52

theorem all_blocks_checked_nat (b : ℕ) (hhi : b < 256) :
    blockCheck b = true := by
  by_cases h0_32 : b < 128
  · by_cases h0_16 : b < 64
    · by_cases h0_8 : b < 32
      · by_cases h0_4 : b < 16
        · by_cases h0_2 : b < 8
          · exact G000.range_checked b (by omega) (by omega)
          · exact G008.range_checked b (by omega) (by omega)
        · by_cases h2_4 : b < 24
          · exact G016.range_checked b (by omega) (by omega)
          · exact G024.range_checked b (by omega) (by omega)
      · by_cases h4_8 : b < 48
        · by_cases h4_6 : b < 40
          · exact G032.range_checked b (by omega) (by omega)
          · exact G040.range_checked b (by omega) (by omega)
        · by_cases h6_8 : b < 56
          · exact G048.range_checked b (by omega) (by omega)
          · exact G056.range_checked b (by omega) (by omega)
    · by_cases h8_16 : b < 96
      · by_cases h8_12 : b < 80
        · by_cases h8_10 : b < 72
          · exact G064.range_checked b (by omega) (by omega)
          · exact G072.range_checked b (by omega) (by omega)
        · by_cases h10_12 : b < 88
          · exact G080.range_checked b (by omega) (by omega)
          · exact G088.range_checked b (by omega) (by omega)
      · by_cases h12_16 : b < 112
        · by_cases h12_14 : b < 104
          · exact G096.range_checked b (by omega) (by omega)
          · exact G104.range_checked b (by omega) (by omega)
        · by_cases h14_16 : b < 120
          · exact G112.range_checked b (by omega) (by omega)
          · exact G120.range_checked b (by omega) (by omega)
  · by_cases h16_32 : b < 192
    · by_cases h16_24 : b < 160
      · by_cases h16_20 : b < 144
        · by_cases h16_18 : b < 136
          · exact G128.range_checked b (by omega) (by omega)
          · exact G136.range_checked b (by omega) (by omega)
        · by_cases h18_20 : b < 152
          · exact G144.range_checked b (by omega) (by omega)
          · exact G152.range_checked b (by omega) (by omega)
      · by_cases h20_24 : b < 176
        · by_cases h20_22 : b < 168
          · exact G160.range_checked b (by omega) (by omega)
          · exact G168.range_checked b (by omega) (by omega)
        · by_cases h22_24 : b < 184
          · exact G176.range_checked b (by omega) (by omega)
          · exact G184.range_checked b (by omega) (by omega)
    · by_cases h24_32 : b < 224
      · by_cases h24_28 : b < 208
        · by_cases h24_26 : b < 200
          · exact G192.range_checked b (by omega) (by omega)
          · exact G200.range_checked b (by omega) (by omega)
        · by_cases h26_28 : b < 216
          · exact G208.range_checked b (by omega) (by omega)
          · exact G216.range_checked b (by omega) (by omega)
      · by_cases h28_32 : b < 240
        · by_cases h28_30 : b < 232
          · exact G224.range_checked b (by omega) (by omega)
          · exact G232.range_checked b (by omega) (by omega)
        · by_cases h30_32 : b < 248
          · exact G240.range_checked b (by omega) (by omega)
          · exact G248.range_checked b (by omega) (by omega)
#print axioms all_blocks_checked_nat

theorem all_blocks_checked (b : Fin 256) : blockCheck b.val = true :=
  all_blocks_checked_nat b.val b.isLt
#print axioms all_blocks_checked

end FCP.BFSSFixed52Independent.BlockChecks
