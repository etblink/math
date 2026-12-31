import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ActiveRange
import diagnostics.Fixed52Generated.P3R000Range
import diagnostics.Fixed52Generated.P3R004Range
import diagnostics.Fixed52Generated.P3R008Range
import diagnostics.Fixed52Generated.P3R012Range
import diagnostics.Fixed52Generated.P3R016Range
import diagnostics.Fixed52Generated.P3R020Range
import diagnostics.Fixed52Generated.P3R024Range
import diagnostics.Fixed52Generated.P3R028Range
import diagnostics.Fixed52Generated.P3R032Range
import diagnostics.Fixed52Generated.P3R036Range
import diagnostics.Fixed52Generated.P3R040Range
import diagnostics.Fixed52Generated.P3R044Range
import diagnostics.Fixed52Generated.P3R048Range
import diagnostics.Fixed52Generated.P3R052Range
import diagnostics.Fixed52Generated.P3R056Range
import diagnostics.Fixed52Generated.P3R060Range
import diagnostics.Fixed52Generated.P3R064Range
import diagnostics.Fixed52Generated.P3R068Range
import diagnostics.Fixed52Generated.P3R072Range
import diagnostics.Fixed52Generated.P3R076Range
import diagnostics.Fixed52Generated.P3R080Range
import diagnostics.Fixed52Generated.P3R084Range
import diagnostics.Fixed52Generated.P3R088Range
import diagnostics.Fixed52Generated.P3R092Range
import diagnostics.Fixed52Generated.P3R096Range
import diagnostics.Fixed52Generated.P3R100Range
import diagnostics.Fixed52Generated.P3R104Range
import diagnostics.Fixed52Generated.P3R108Range
import diagnostics.Fixed52Generated.P3R112Range
import diagnostics.Fixed52Generated.P3R116Range
import diagnostics.Fixed52Generated.P3R120Range
import diagnostics.Fixed52Generated.P3R124Range
import diagnostics.Fixed52Generated.P3R128Range
import diagnostics.Fixed52Generated.P3R132Range
import diagnostics.Fixed52Generated.P3R136Range
import diagnostics.Fixed52Generated.P3R140Range
import diagnostics.Fixed52Generated.P3R144Range
import diagnostics.Fixed52Generated.P3R148Range
import diagnostics.Fixed52Generated.P3R152Range
import diagnostics.Fixed52Generated.P3R156Range
import diagnostics.Fixed52Generated.P3R160Range
import diagnostics.Fixed52Generated.P3R164Range
import diagnostics.Fixed52Generated.P3R168Range
import diagnostics.Fixed52Generated.P3R172Range
import diagnostics.Fixed52Generated.P3R176Range
import diagnostics.Fixed52Generated.P3R180Range
import diagnostics.Fixed52Generated.P3R184Range
import diagnostics.Fixed52Generated.P3R188Range
import diagnostics.Fixed52Generated.P3R192Range
import diagnostics.Fixed52Generated.P3R196Range
import diagnostics.Fixed52Generated.P3R200Range
import diagnostics.Fixed52Generated.P3R204Range
import diagnostics.Fixed52Generated.P3R208Range
import diagnostics.Fixed52Generated.P3R212Range
import diagnostics.Fixed52Generated.P3R216Range
import diagnostics.Fixed52Generated.P3R220Range
import diagnostics.Fixed52Generated.P3R224Range
import diagnostics.Fixed52Generated.P3R228Range
import diagnostics.Fixed52Generated.P3R232Range
import diagnostics.Fixed52Generated.P3R236Range
import diagnostics.Fixed52Generated.P3R240Range
import diagnostics.Fixed52Generated.P3R244Range
import diagnostics.Fixed52Generated.P3R248Range
import diagnostics.Fixed52Generated.P3R252Range

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G

theorem global_plane3_range0_8 : ActiveBucketRange 3 0 8 :=
  activeBucketRange_join 3 0 4 8
    FCP.BFSSFixed52Independent.Generated.P3R000.range_zero FCP.BFSSFixed52Independent.Generated.P3R004.range_zero

theorem global_plane3_range8_16 : ActiveBucketRange 3 8 16 :=
  activeBucketRange_join 3 8 12 16
    FCP.BFSSFixed52Independent.Generated.P3R008.range_zero FCP.BFSSFixed52Independent.Generated.P3R012.range_zero

theorem global_plane3_range16_24 : ActiveBucketRange 3 16 24 :=
  activeBucketRange_join 3 16 20 24
    FCP.BFSSFixed52Independent.Generated.P3R016.range_zero FCP.BFSSFixed52Independent.Generated.P3R020.range_zero

theorem global_plane3_range24_32 : ActiveBucketRange 3 24 32 :=
  activeBucketRange_join 3 24 28 32
    FCP.BFSSFixed52Independent.Generated.P3R024.range_zero FCP.BFSSFixed52Independent.Generated.P3R028.range_zero

theorem global_plane3_range32_40 : ActiveBucketRange 3 32 40 :=
  activeBucketRange_join 3 32 36 40
    FCP.BFSSFixed52Independent.Generated.P3R032.range_zero FCP.BFSSFixed52Independent.Generated.P3R036.range_zero

theorem global_plane3_range40_48 : ActiveBucketRange 3 40 48 :=
  activeBucketRange_join 3 40 44 48
    FCP.BFSSFixed52Independent.Generated.P3R040.range_zero FCP.BFSSFixed52Independent.Generated.P3R044.range_zero

theorem global_plane3_range48_56 : ActiveBucketRange 3 48 56 :=
  activeBucketRange_join 3 48 52 56
    FCP.BFSSFixed52Independent.Generated.P3R048.range_zero FCP.BFSSFixed52Independent.Generated.P3R052.range_zero

theorem global_plane3_range56_64 : ActiveBucketRange 3 56 64 :=
  activeBucketRange_join 3 56 60 64
    FCP.BFSSFixed52Independent.Generated.P3R056.range_zero FCP.BFSSFixed52Independent.Generated.P3R060.range_zero

theorem global_plane3_range64_72 : ActiveBucketRange 3 64 72 :=
  activeBucketRange_join 3 64 68 72
    FCP.BFSSFixed52Independent.Generated.P3R064.range_zero FCP.BFSSFixed52Independent.Generated.P3R068.range_zero

theorem global_plane3_range72_80 : ActiveBucketRange 3 72 80 :=
  activeBucketRange_join 3 72 76 80
    FCP.BFSSFixed52Independent.Generated.P3R072.range_zero FCP.BFSSFixed52Independent.Generated.P3R076.range_zero

theorem global_plane3_range80_88 : ActiveBucketRange 3 80 88 :=
  activeBucketRange_join 3 80 84 88
    FCP.BFSSFixed52Independent.Generated.P3R080.range_zero FCP.BFSSFixed52Independent.Generated.P3R084.range_zero

theorem global_plane3_range88_96 : ActiveBucketRange 3 88 96 :=
  activeBucketRange_join 3 88 92 96
    FCP.BFSSFixed52Independent.Generated.P3R088.range_zero FCP.BFSSFixed52Independent.Generated.P3R092.range_zero

theorem global_plane3_range96_104 : ActiveBucketRange 3 96 104 :=
  activeBucketRange_join 3 96 100 104
    FCP.BFSSFixed52Independent.Generated.P3R096.range_zero FCP.BFSSFixed52Independent.Generated.P3R100.range_zero

theorem global_plane3_range104_112 : ActiveBucketRange 3 104 112 :=
  activeBucketRange_join 3 104 108 112
    FCP.BFSSFixed52Independent.Generated.P3R104.range_zero FCP.BFSSFixed52Independent.Generated.P3R108.range_zero

theorem global_plane3_range112_120 : ActiveBucketRange 3 112 120 :=
  activeBucketRange_join 3 112 116 120
    FCP.BFSSFixed52Independent.Generated.P3R112.range_zero FCP.BFSSFixed52Independent.Generated.P3R116.range_zero

theorem global_plane3_range120_128 : ActiveBucketRange 3 120 128 :=
  activeBucketRange_join 3 120 124 128
    FCP.BFSSFixed52Independent.Generated.P3R120.range_zero FCP.BFSSFixed52Independent.Generated.P3R124.range_zero

theorem global_plane3_range128_136 : ActiveBucketRange 3 128 136 :=
  activeBucketRange_join 3 128 132 136
    FCP.BFSSFixed52Independent.Generated.P3R128.range_zero FCP.BFSSFixed52Independent.Generated.P3R132.range_zero

theorem global_plane3_range136_144 : ActiveBucketRange 3 136 144 :=
  activeBucketRange_join 3 136 140 144
    FCP.BFSSFixed52Independent.Generated.P3R136.range_zero FCP.BFSSFixed52Independent.Generated.P3R140.range_zero

theorem global_plane3_range144_152 : ActiveBucketRange 3 144 152 :=
  activeBucketRange_join 3 144 148 152
    FCP.BFSSFixed52Independent.Generated.P3R144.range_zero FCP.BFSSFixed52Independent.Generated.P3R148.range_zero

theorem global_plane3_range152_160 : ActiveBucketRange 3 152 160 :=
  activeBucketRange_join 3 152 156 160
    FCP.BFSSFixed52Independent.Generated.P3R152.range_zero FCP.BFSSFixed52Independent.Generated.P3R156.range_zero

theorem global_plane3_range160_168 : ActiveBucketRange 3 160 168 :=
  activeBucketRange_join 3 160 164 168
    FCP.BFSSFixed52Independent.Generated.P3R160.range_zero FCP.BFSSFixed52Independent.Generated.P3R164.range_zero

theorem global_plane3_range168_176 : ActiveBucketRange 3 168 176 :=
  activeBucketRange_join 3 168 172 176
    FCP.BFSSFixed52Independent.Generated.P3R168.range_zero FCP.BFSSFixed52Independent.Generated.P3R172.range_zero

theorem global_plane3_range176_184 : ActiveBucketRange 3 176 184 :=
  activeBucketRange_join 3 176 180 184
    FCP.BFSSFixed52Independent.Generated.P3R176.range_zero FCP.BFSSFixed52Independent.Generated.P3R180.range_zero

theorem global_plane3_range184_192 : ActiveBucketRange 3 184 192 :=
  activeBucketRange_join 3 184 188 192
    FCP.BFSSFixed52Independent.Generated.P3R184.range_zero FCP.BFSSFixed52Independent.Generated.P3R188.range_zero

theorem global_plane3_range192_200 : ActiveBucketRange 3 192 200 :=
  activeBucketRange_join 3 192 196 200
    FCP.BFSSFixed52Independent.Generated.P3R192.range_zero FCP.BFSSFixed52Independent.Generated.P3R196.range_zero

theorem global_plane3_range200_208 : ActiveBucketRange 3 200 208 :=
  activeBucketRange_join 3 200 204 208
    FCP.BFSSFixed52Independent.Generated.P3R200.range_zero FCP.BFSSFixed52Independent.Generated.P3R204.range_zero

theorem global_plane3_range208_216 : ActiveBucketRange 3 208 216 :=
  activeBucketRange_join 3 208 212 216
    FCP.BFSSFixed52Independent.Generated.P3R208.range_zero FCP.BFSSFixed52Independent.Generated.P3R212.range_zero

theorem global_plane3_range216_224 : ActiveBucketRange 3 216 224 :=
  activeBucketRange_join 3 216 220 224
    FCP.BFSSFixed52Independent.Generated.P3R216.range_zero FCP.BFSSFixed52Independent.Generated.P3R220.range_zero

theorem global_plane3_range224_232 : ActiveBucketRange 3 224 232 :=
  activeBucketRange_join 3 224 228 232
    FCP.BFSSFixed52Independent.Generated.P3R224.range_zero FCP.BFSSFixed52Independent.Generated.P3R228.range_zero

theorem global_plane3_range232_240 : ActiveBucketRange 3 232 240 :=
  activeBucketRange_join 3 232 236 240
    FCP.BFSSFixed52Independent.Generated.P3R232.range_zero FCP.BFSSFixed52Independent.Generated.P3R236.range_zero

theorem global_plane3_range240_248 : ActiveBucketRange 3 240 248 :=
  activeBucketRange_join 3 240 244 248
    FCP.BFSSFixed52Independent.Generated.P3R240.range_zero FCP.BFSSFixed52Independent.Generated.P3R244.range_zero

theorem global_plane3_range248_256 : ActiveBucketRange 3 248 256 :=
  activeBucketRange_join 3 248 252 256
    FCP.BFSSFixed52Independent.Generated.P3R248.range_zero FCP.BFSSFixed52Independent.Generated.P3R252.range_zero

theorem global_plane3_range0_16 : ActiveBucketRange 3 0 16 :=
  activeBucketRange_join 3 0 8 16
    global_plane3_range0_8 global_plane3_range8_16

theorem global_plane3_range16_32 : ActiveBucketRange 3 16 32 :=
  activeBucketRange_join 3 16 24 32
    global_plane3_range16_24 global_plane3_range24_32

theorem global_plane3_range32_48 : ActiveBucketRange 3 32 48 :=
  activeBucketRange_join 3 32 40 48
    global_plane3_range32_40 global_plane3_range40_48

theorem global_plane3_range48_64 : ActiveBucketRange 3 48 64 :=
  activeBucketRange_join 3 48 56 64
    global_plane3_range48_56 global_plane3_range56_64

theorem global_plane3_range64_80 : ActiveBucketRange 3 64 80 :=
  activeBucketRange_join 3 64 72 80
    global_plane3_range64_72 global_plane3_range72_80

theorem global_plane3_range80_96 : ActiveBucketRange 3 80 96 :=
  activeBucketRange_join 3 80 88 96
    global_plane3_range80_88 global_plane3_range88_96

theorem global_plane3_range96_112 : ActiveBucketRange 3 96 112 :=
  activeBucketRange_join 3 96 104 112
    global_plane3_range96_104 global_plane3_range104_112

theorem global_plane3_range112_128 : ActiveBucketRange 3 112 128 :=
  activeBucketRange_join 3 112 120 128
    global_plane3_range112_120 global_plane3_range120_128

theorem global_plane3_range128_144 : ActiveBucketRange 3 128 144 :=
  activeBucketRange_join 3 128 136 144
    global_plane3_range128_136 global_plane3_range136_144

theorem global_plane3_range144_160 : ActiveBucketRange 3 144 160 :=
  activeBucketRange_join 3 144 152 160
    global_plane3_range144_152 global_plane3_range152_160

theorem global_plane3_range160_176 : ActiveBucketRange 3 160 176 :=
  activeBucketRange_join 3 160 168 176
    global_plane3_range160_168 global_plane3_range168_176

theorem global_plane3_range176_192 : ActiveBucketRange 3 176 192 :=
  activeBucketRange_join 3 176 184 192
    global_plane3_range176_184 global_plane3_range184_192

theorem global_plane3_range192_208 : ActiveBucketRange 3 192 208 :=
  activeBucketRange_join 3 192 200 208
    global_plane3_range192_200 global_plane3_range200_208

theorem global_plane3_range208_224 : ActiveBucketRange 3 208 224 :=
  activeBucketRange_join 3 208 216 224
    global_plane3_range208_216 global_plane3_range216_224

theorem global_plane3_range224_240 : ActiveBucketRange 3 224 240 :=
  activeBucketRange_join 3 224 232 240
    global_plane3_range224_232 global_plane3_range232_240

theorem global_plane3_range240_256 : ActiveBucketRange 3 240 256 :=
  activeBucketRange_join 3 240 248 256
    global_plane3_range240_248 global_plane3_range248_256

theorem global_plane3_range0_32 : ActiveBucketRange 3 0 32 :=
  activeBucketRange_join 3 0 16 32
    global_plane3_range0_16 global_plane3_range16_32

theorem global_plane3_range32_64 : ActiveBucketRange 3 32 64 :=
  activeBucketRange_join 3 32 48 64
    global_plane3_range32_48 global_plane3_range48_64

theorem global_plane3_range64_96 : ActiveBucketRange 3 64 96 :=
  activeBucketRange_join 3 64 80 96
    global_plane3_range64_80 global_plane3_range80_96

theorem global_plane3_range96_128 : ActiveBucketRange 3 96 128 :=
  activeBucketRange_join 3 96 112 128
    global_plane3_range96_112 global_plane3_range112_128

theorem global_plane3_range128_160 : ActiveBucketRange 3 128 160 :=
  activeBucketRange_join 3 128 144 160
    global_plane3_range128_144 global_plane3_range144_160

theorem global_plane3_range160_192 : ActiveBucketRange 3 160 192 :=
  activeBucketRange_join 3 160 176 192
    global_plane3_range160_176 global_plane3_range176_192

theorem global_plane3_range192_224 : ActiveBucketRange 3 192 224 :=
  activeBucketRange_join 3 192 208 224
    global_plane3_range192_208 global_plane3_range208_224

theorem global_plane3_range224_256 : ActiveBucketRange 3 224 256 :=
  activeBucketRange_join 3 224 240 256
    global_plane3_range224_240 global_plane3_range240_256

theorem global_plane3_range0_64 : ActiveBucketRange 3 0 64 :=
  activeBucketRange_join 3 0 32 64
    global_plane3_range0_32 global_plane3_range32_64

theorem global_plane3_range64_128 : ActiveBucketRange 3 64 128 :=
  activeBucketRange_join 3 64 96 128
    global_plane3_range64_96 global_plane3_range96_128

theorem global_plane3_range128_192 : ActiveBucketRange 3 128 192 :=
  activeBucketRange_join 3 128 160 192
    global_plane3_range128_160 global_plane3_range160_192

theorem global_plane3_range192_256 : ActiveBucketRange 3 192 256 :=
  activeBucketRange_join 3 192 224 256
    global_plane3_range192_224 global_plane3_range224_256

theorem global_plane3_range0_128 : ActiveBucketRange 3 0 128 :=
  activeBucketRange_join 3 0 64 128
    global_plane3_range0_64 global_plane3_range64_128

theorem global_plane3_range128_256 : ActiveBucketRange 3 128 256 :=
  activeBucketRange_join 3 128 192 256
    global_plane3_range128_192 global_plane3_range192_256

theorem global_plane3_range0_256 : ActiveBucketRange 3 0 256 :=
  activeBucketRange_join 3 0 128 256
    global_plane3_range0_128 global_plane3_range128_256

#print axioms global_plane3_range0_256

end
end FCP.BFSSFixed52Independent
