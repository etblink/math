import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ActiveRange
import diagnostics.Fixed52Generated.P1R000Range
import diagnostics.Fixed52Generated.P1R004Range
import diagnostics.Fixed52Generated.P1R008Range
import diagnostics.Fixed52Generated.P1R012Range
import diagnostics.Fixed52Generated.P1R016Range
import diagnostics.Fixed52Generated.P1R020Range
import diagnostics.Fixed52Generated.P1R024Range
import diagnostics.Fixed52Generated.P1R028Range
import diagnostics.Fixed52Generated.P1R032Range
import diagnostics.Fixed52Generated.P1R036Range
import diagnostics.Fixed52Generated.P1R040Range
import diagnostics.Fixed52Generated.P1R044Range
import diagnostics.Fixed52Generated.P1R048Range
import diagnostics.Fixed52Generated.P1R052Range
import diagnostics.Fixed52Generated.P1R056Range
import diagnostics.Fixed52Generated.P1R060Range
import diagnostics.Fixed52Generated.P1R064Range
import diagnostics.Fixed52Generated.P1R068Range
import diagnostics.Fixed52Generated.P1R072Range
import diagnostics.Fixed52Generated.P1R076Range
import diagnostics.Fixed52Generated.P1R080Range
import diagnostics.Fixed52Generated.P1R084Range
import diagnostics.Fixed52Generated.P1R088Range
import diagnostics.Fixed52Generated.P1R092Range
import diagnostics.Fixed52Generated.P1R096Range
import diagnostics.Fixed52Generated.P1R100Range
import diagnostics.Fixed52Generated.P1R104Range
import diagnostics.Fixed52Generated.P1R108Range
import diagnostics.Fixed52Generated.P1R112Range
import diagnostics.Fixed52Generated.P1R116Range
import diagnostics.Fixed52Generated.P1R120Range
import diagnostics.Fixed52Generated.P1R124Range
import diagnostics.Fixed52Generated.P1R128Range
import diagnostics.Fixed52Generated.P1R132Range
import diagnostics.Fixed52Generated.P1R136Range
import diagnostics.Fixed52Generated.P1R140Range
import diagnostics.Fixed52Generated.P1R144Range
import diagnostics.Fixed52Generated.P1R148Range
import diagnostics.Fixed52Generated.P1R152Range
import diagnostics.Fixed52Generated.P1R156Range
import diagnostics.Fixed52Generated.P1R160Range
import diagnostics.Fixed52Generated.P1R164Range
import diagnostics.Fixed52Generated.P1R168Range
import diagnostics.Fixed52Generated.P1R172Range
import diagnostics.Fixed52Generated.P1R176Range
import diagnostics.Fixed52Generated.P1R180Range
import diagnostics.Fixed52Generated.P1R184Range
import diagnostics.Fixed52Generated.P1R188Range
import diagnostics.Fixed52Generated.P1R192Range
import diagnostics.Fixed52Generated.P1R196Range
import diagnostics.Fixed52Generated.P1R200Range
import diagnostics.Fixed52Generated.P1R204Range
import diagnostics.Fixed52Generated.P1R208Range
import diagnostics.Fixed52Generated.P1R212Range
import diagnostics.Fixed52Generated.P1R216Range
import diagnostics.Fixed52Generated.P1R220Range
import diagnostics.Fixed52Generated.P1R224Range
import diagnostics.Fixed52Generated.P1R228Range
import diagnostics.Fixed52Generated.P1R232Range
import diagnostics.Fixed52Generated.P1R236Range
import diagnostics.Fixed52Generated.P1R240Range
import diagnostics.Fixed52Generated.P1R244Range
import diagnostics.Fixed52Generated.P1R248Range
import diagnostics.Fixed52Generated.P1R252Range

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G

theorem global_plane1_range0_8 : ActiveBucketRange 1 0 8 :=
  activeBucketRange_join 1 0 4 8
    FCP.BFSSFixed52Independent.Generated.P1R000.range_zero FCP.BFSSFixed52Independent.Generated.P1R004.range_zero

theorem global_plane1_range8_16 : ActiveBucketRange 1 8 16 :=
  activeBucketRange_join 1 8 12 16
    FCP.BFSSFixed52Independent.Generated.P1R008.range_zero FCP.BFSSFixed52Independent.Generated.P1R012.range_zero

theorem global_plane1_range16_24 : ActiveBucketRange 1 16 24 :=
  activeBucketRange_join 1 16 20 24
    FCP.BFSSFixed52Independent.Generated.P1R016.range_zero FCP.BFSSFixed52Independent.Generated.P1R020.range_zero

theorem global_plane1_range24_32 : ActiveBucketRange 1 24 32 :=
  activeBucketRange_join 1 24 28 32
    FCP.BFSSFixed52Independent.Generated.P1R024.range_zero FCP.BFSSFixed52Independent.Generated.P1R028.range_zero

theorem global_plane1_range32_40 : ActiveBucketRange 1 32 40 :=
  activeBucketRange_join 1 32 36 40
    FCP.BFSSFixed52Independent.Generated.P1R032.range_zero FCP.BFSSFixed52Independent.Generated.P1R036.range_zero

theorem global_plane1_range40_48 : ActiveBucketRange 1 40 48 :=
  activeBucketRange_join 1 40 44 48
    FCP.BFSSFixed52Independent.Generated.P1R040.range_zero FCP.BFSSFixed52Independent.Generated.P1R044.range_zero

theorem global_plane1_range48_56 : ActiveBucketRange 1 48 56 :=
  activeBucketRange_join 1 48 52 56
    FCP.BFSSFixed52Independent.Generated.P1R048.range_zero FCP.BFSSFixed52Independent.Generated.P1R052.range_zero

theorem global_plane1_range56_64 : ActiveBucketRange 1 56 64 :=
  activeBucketRange_join 1 56 60 64
    FCP.BFSSFixed52Independent.Generated.P1R056.range_zero FCP.BFSSFixed52Independent.Generated.P1R060.range_zero

theorem global_plane1_range64_72 : ActiveBucketRange 1 64 72 :=
  activeBucketRange_join 1 64 68 72
    FCP.BFSSFixed52Independent.Generated.P1R064.range_zero FCP.BFSSFixed52Independent.Generated.P1R068.range_zero

theorem global_plane1_range72_80 : ActiveBucketRange 1 72 80 :=
  activeBucketRange_join 1 72 76 80
    FCP.BFSSFixed52Independent.Generated.P1R072.range_zero FCP.BFSSFixed52Independent.Generated.P1R076.range_zero

theorem global_plane1_range80_88 : ActiveBucketRange 1 80 88 :=
  activeBucketRange_join 1 80 84 88
    FCP.BFSSFixed52Independent.Generated.P1R080.range_zero FCP.BFSSFixed52Independent.Generated.P1R084.range_zero

theorem global_plane1_range88_96 : ActiveBucketRange 1 88 96 :=
  activeBucketRange_join 1 88 92 96
    FCP.BFSSFixed52Independent.Generated.P1R088.range_zero FCP.BFSSFixed52Independent.Generated.P1R092.range_zero

theorem global_plane1_range96_104 : ActiveBucketRange 1 96 104 :=
  activeBucketRange_join 1 96 100 104
    FCP.BFSSFixed52Independent.Generated.P1R096.range_zero FCP.BFSSFixed52Independent.Generated.P1R100.range_zero

theorem global_plane1_range104_112 : ActiveBucketRange 1 104 112 :=
  activeBucketRange_join 1 104 108 112
    FCP.BFSSFixed52Independent.Generated.P1R104.range_zero FCP.BFSSFixed52Independent.Generated.P1R108.range_zero

theorem global_plane1_range112_120 : ActiveBucketRange 1 112 120 :=
  activeBucketRange_join 1 112 116 120
    FCP.BFSSFixed52Independent.Generated.P1R112.range_zero FCP.BFSSFixed52Independent.Generated.P1R116.range_zero

theorem global_plane1_range120_128 : ActiveBucketRange 1 120 128 :=
  activeBucketRange_join 1 120 124 128
    FCP.BFSSFixed52Independent.Generated.P1R120.range_zero FCP.BFSSFixed52Independent.Generated.P1R124.range_zero

theorem global_plane1_range128_136 : ActiveBucketRange 1 128 136 :=
  activeBucketRange_join 1 128 132 136
    FCP.BFSSFixed52Independent.Generated.P1R128.range_zero FCP.BFSSFixed52Independent.Generated.P1R132.range_zero

theorem global_plane1_range136_144 : ActiveBucketRange 1 136 144 :=
  activeBucketRange_join 1 136 140 144
    FCP.BFSSFixed52Independent.Generated.P1R136.range_zero FCP.BFSSFixed52Independent.Generated.P1R140.range_zero

theorem global_plane1_range144_152 : ActiveBucketRange 1 144 152 :=
  activeBucketRange_join 1 144 148 152
    FCP.BFSSFixed52Independent.Generated.P1R144.range_zero FCP.BFSSFixed52Independent.Generated.P1R148.range_zero

theorem global_plane1_range152_160 : ActiveBucketRange 1 152 160 :=
  activeBucketRange_join 1 152 156 160
    FCP.BFSSFixed52Independent.Generated.P1R152.range_zero FCP.BFSSFixed52Independent.Generated.P1R156.range_zero

theorem global_plane1_range160_168 : ActiveBucketRange 1 160 168 :=
  activeBucketRange_join 1 160 164 168
    FCP.BFSSFixed52Independent.Generated.P1R160.range_zero FCP.BFSSFixed52Independent.Generated.P1R164.range_zero

theorem global_plane1_range168_176 : ActiveBucketRange 1 168 176 :=
  activeBucketRange_join 1 168 172 176
    FCP.BFSSFixed52Independent.Generated.P1R168.range_zero FCP.BFSSFixed52Independent.Generated.P1R172.range_zero

theorem global_plane1_range176_184 : ActiveBucketRange 1 176 184 :=
  activeBucketRange_join 1 176 180 184
    FCP.BFSSFixed52Independent.Generated.P1R176.range_zero FCP.BFSSFixed52Independent.Generated.P1R180.range_zero

theorem global_plane1_range184_192 : ActiveBucketRange 1 184 192 :=
  activeBucketRange_join 1 184 188 192
    FCP.BFSSFixed52Independent.Generated.P1R184.range_zero FCP.BFSSFixed52Independent.Generated.P1R188.range_zero

theorem global_plane1_range192_200 : ActiveBucketRange 1 192 200 :=
  activeBucketRange_join 1 192 196 200
    FCP.BFSSFixed52Independent.Generated.P1R192.range_zero FCP.BFSSFixed52Independent.Generated.P1R196.range_zero

theorem global_plane1_range200_208 : ActiveBucketRange 1 200 208 :=
  activeBucketRange_join 1 200 204 208
    FCP.BFSSFixed52Independent.Generated.P1R200.range_zero FCP.BFSSFixed52Independent.Generated.P1R204.range_zero

theorem global_plane1_range208_216 : ActiveBucketRange 1 208 216 :=
  activeBucketRange_join 1 208 212 216
    FCP.BFSSFixed52Independent.Generated.P1R208.range_zero FCP.BFSSFixed52Independent.Generated.P1R212.range_zero

theorem global_plane1_range216_224 : ActiveBucketRange 1 216 224 :=
  activeBucketRange_join 1 216 220 224
    FCP.BFSSFixed52Independent.Generated.P1R216.range_zero FCP.BFSSFixed52Independent.Generated.P1R220.range_zero

theorem global_plane1_range224_232 : ActiveBucketRange 1 224 232 :=
  activeBucketRange_join 1 224 228 232
    FCP.BFSSFixed52Independent.Generated.P1R224.range_zero FCP.BFSSFixed52Independent.Generated.P1R228.range_zero

theorem global_plane1_range232_240 : ActiveBucketRange 1 232 240 :=
  activeBucketRange_join 1 232 236 240
    FCP.BFSSFixed52Independent.Generated.P1R232.range_zero FCP.BFSSFixed52Independent.Generated.P1R236.range_zero

theorem global_plane1_range240_248 : ActiveBucketRange 1 240 248 :=
  activeBucketRange_join 1 240 244 248
    FCP.BFSSFixed52Independent.Generated.P1R240.range_zero FCP.BFSSFixed52Independent.Generated.P1R244.range_zero

theorem global_plane1_range248_256 : ActiveBucketRange 1 248 256 :=
  activeBucketRange_join 1 248 252 256
    FCP.BFSSFixed52Independent.Generated.P1R248.range_zero FCP.BFSSFixed52Independent.Generated.P1R252.range_zero

theorem global_plane1_range0_16 : ActiveBucketRange 1 0 16 :=
  activeBucketRange_join 1 0 8 16
    global_plane1_range0_8 global_plane1_range8_16

theorem global_plane1_range16_32 : ActiveBucketRange 1 16 32 :=
  activeBucketRange_join 1 16 24 32
    global_plane1_range16_24 global_plane1_range24_32

theorem global_plane1_range32_48 : ActiveBucketRange 1 32 48 :=
  activeBucketRange_join 1 32 40 48
    global_plane1_range32_40 global_plane1_range40_48

theorem global_plane1_range48_64 : ActiveBucketRange 1 48 64 :=
  activeBucketRange_join 1 48 56 64
    global_plane1_range48_56 global_plane1_range56_64

theorem global_plane1_range64_80 : ActiveBucketRange 1 64 80 :=
  activeBucketRange_join 1 64 72 80
    global_plane1_range64_72 global_plane1_range72_80

theorem global_plane1_range80_96 : ActiveBucketRange 1 80 96 :=
  activeBucketRange_join 1 80 88 96
    global_plane1_range80_88 global_plane1_range88_96

theorem global_plane1_range96_112 : ActiveBucketRange 1 96 112 :=
  activeBucketRange_join 1 96 104 112
    global_plane1_range96_104 global_plane1_range104_112

theorem global_plane1_range112_128 : ActiveBucketRange 1 112 128 :=
  activeBucketRange_join 1 112 120 128
    global_plane1_range112_120 global_plane1_range120_128

theorem global_plane1_range128_144 : ActiveBucketRange 1 128 144 :=
  activeBucketRange_join 1 128 136 144
    global_plane1_range128_136 global_plane1_range136_144

theorem global_plane1_range144_160 : ActiveBucketRange 1 144 160 :=
  activeBucketRange_join 1 144 152 160
    global_plane1_range144_152 global_plane1_range152_160

theorem global_plane1_range160_176 : ActiveBucketRange 1 160 176 :=
  activeBucketRange_join 1 160 168 176
    global_plane1_range160_168 global_plane1_range168_176

theorem global_plane1_range176_192 : ActiveBucketRange 1 176 192 :=
  activeBucketRange_join 1 176 184 192
    global_plane1_range176_184 global_plane1_range184_192

theorem global_plane1_range192_208 : ActiveBucketRange 1 192 208 :=
  activeBucketRange_join 1 192 200 208
    global_plane1_range192_200 global_plane1_range200_208

theorem global_plane1_range208_224 : ActiveBucketRange 1 208 224 :=
  activeBucketRange_join 1 208 216 224
    global_plane1_range208_216 global_plane1_range216_224

theorem global_plane1_range224_240 : ActiveBucketRange 1 224 240 :=
  activeBucketRange_join 1 224 232 240
    global_plane1_range224_232 global_plane1_range232_240

theorem global_plane1_range240_256 : ActiveBucketRange 1 240 256 :=
  activeBucketRange_join 1 240 248 256
    global_plane1_range240_248 global_plane1_range248_256

theorem global_plane1_range0_32 : ActiveBucketRange 1 0 32 :=
  activeBucketRange_join 1 0 16 32
    global_plane1_range0_16 global_plane1_range16_32

theorem global_plane1_range32_64 : ActiveBucketRange 1 32 64 :=
  activeBucketRange_join 1 32 48 64
    global_plane1_range32_48 global_plane1_range48_64

theorem global_plane1_range64_96 : ActiveBucketRange 1 64 96 :=
  activeBucketRange_join 1 64 80 96
    global_plane1_range64_80 global_plane1_range80_96

theorem global_plane1_range96_128 : ActiveBucketRange 1 96 128 :=
  activeBucketRange_join 1 96 112 128
    global_plane1_range96_112 global_plane1_range112_128

theorem global_plane1_range128_160 : ActiveBucketRange 1 128 160 :=
  activeBucketRange_join 1 128 144 160
    global_plane1_range128_144 global_plane1_range144_160

theorem global_plane1_range160_192 : ActiveBucketRange 1 160 192 :=
  activeBucketRange_join 1 160 176 192
    global_plane1_range160_176 global_plane1_range176_192

theorem global_plane1_range192_224 : ActiveBucketRange 1 192 224 :=
  activeBucketRange_join 1 192 208 224
    global_plane1_range192_208 global_plane1_range208_224

theorem global_plane1_range224_256 : ActiveBucketRange 1 224 256 :=
  activeBucketRange_join 1 224 240 256
    global_plane1_range224_240 global_plane1_range240_256

theorem global_plane1_range0_64 : ActiveBucketRange 1 0 64 :=
  activeBucketRange_join 1 0 32 64
    global_plane1_range0_32 global_plane1_range32_64

theorem global_plane1_range64_128 : ActiveBucketRange 1 64 128 :=
  activeBucketRange_join 1 64 96 128
    global_plane1_range64_96 global_plane1_range96_128

theorem global_plane1_range128_192 : ActiveBucketRange 1 128 192 :=
  activeBucketRange_join 1 128 160 192
    global_plane1_range128_160 global_plane1_range160_192

theorem global_plane1_range192_256 : ActiveBucketRange 1 192 256 :=
  activeBucketRange_join 1 192 224 256
    global_plane1_range192_224 global_plane1_range224_256

theorem global_plane1_range0_128 : ActiveBucketRange 1 0 128 :=
  activeBucketRange_join 1 0 64 128
    global_plane1_range0_64 global_plane1_range64_128

theorem global_plane1_range128_256 : ActiveBucketRange 1 128 256 :=
  activeBucketRange_join 1 128 192 256
    global_plane1_range128_192 global_plane1_range192_256

theorem global_plane1_range0_256 : ActiveBucketRange 1 0 256 :=
  activeBucketRange_join 1 0 128 256
    global_plane1_range0_128 global_plane1_range128_256

#print axioms global_plane1_range0_256

end
end FCP.BFSSFixed52Independent
