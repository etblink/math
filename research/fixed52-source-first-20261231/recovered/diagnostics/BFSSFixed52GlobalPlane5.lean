import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ActiveRange
import diagnostics.Fixed52Generated.P5R000Range
import diagnostics.Fixed52Generated.P5R004Range
import diagnostics.Fixed52Generated.P5R008Range
import diagnostics.Fixed52Generated.P5R012Range
import diagnostics.Fixed52Generated.P5R016Range
import diagnostics.Fixed52Generated.P5R020Range
import diagnostics.Fixed52Generated.P5R024Range
import diagnostics.Fixed52Generated.P5R028Range
import diagnostics.Fixed52Generated.P5R032Range
import diagnostics.Fixed52Generated.P5R036Range
import diagnostics.Fixed52Generated.P5R040Range
import diagnostics.Fixed52Generated.P5R044Range
import diagnostics.Fixed52Generated.P5R048Range
import diagnostics.Fixed52Generated.P5R052Range
import diagnostics.Fixed52Generated.P5R056Range
import diagnostics.Fixed52Generated.P5R060Range
import diagnostics.Fixed52Generated.P5R064Range
import diagnostics.Fixed52Generated.P5R068Range
import diagnostics.Fixed52Generated.P5R072Range
import diagnostics.Fixed52Generated.P5R076Range
import diagnostics.Fixed52Generated.P5R080Range
import diagnostics.Fixed52Generated.P5R084Range
import diagnostics.Fixed52Generated.P5R088Range
import diagnostics.Fixed52Generated.P5R092Range
import diagnostics.Fixed52Generated.P5R096Range
import diagnostics.Fixed52Generated.P5R100Range
import diagnostics.Fixed52Generated.P5R104Range
import diagnostics.Fixed52Generated.P5R108Range
import diagnostics.Fixed52Generated.P5R112Range
import diagnostics.Fixed52Generated.P5R116Range
import diagnostics.Fixed52Generated.P5R120Range
import diagnostics.Fixed52Generated.P5R124Range
import diagnostics.Fixed52Generated.P5R128Range
import diagnostics.Fixed52Generated.P5R132Range
import diagnostics.Fixed52Generated.P5R136Range
import diagnostics.Fixed52Generated.P5R140Range
import diagnostics.Fixed52Generated.P5R144Range
import diagnostics.Fixed52Generated.P5R148Range
import diagnostics.Fixed52Generated.P5R152Range
import diagnostics.Fixed52Generated.P5R156Range
import diagnostics.Fixed52Generated.P5R160Range
import diagnostics.Fixed52Generated.P5R164Range
import diagnostics.Fixed52Generated.P5R168Range
import diagnostics.Fixed52Generated.P5R172Range
import diagnostics.Fixed52Generated.P5R176Range
import diagnostics.Fixed52Generated.P5R180Range
import diagnostics.Fixed52Generated.P5R184Range
import diagnostics.Fixed52Generated.P5R188Range
import diagnostics.Fixed52Generated.P5R192Range
import diagnostics.Fixed52Generated.P5R196Range
import diagnostics.Fixed52Generated.P5R200Range
import diagnostics.Fixed52Generated.P5R204Range
import diagnostics.Fixed52Generated.P5R208Range
import diagnostics.Fixed52Generated.P5R212Range
import diagnostics.Fixed52Generated.P5R216Range
import diagnostics.Fixed52Generated.P5R220Range
import diagnostics.Fixed52Generated.P5R224Range
import diagnostics.Fixed52Generated.P5R228Range
import diagnostics.Fixed52Generated.P5R232Range
import diagnostics.Fixed52Generated.P5R236Range
import diagnostics.Fixed52Generated.P5R240Range
import diagnostics.Fixed52Generated.P5R244Range
import diagnostics.Fixed52Generated.P5R248Range
import diagnostics.Fixed52Generated.P5R252Range

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G

theorem global_plane5_range0_8 : ActiveBucketRange 5 0 8 :=
  activeBucketRange_join 5 0 4 8
    FCP.BFSSFixed52Independent.Generated.P5R000.range_zero FCP.BFSSFixed52Independent.Generated.P5R004.range_zero

theorem global_plane5_range8_16 : ActiveBucketRange 5 8 16 :=
  activeBucketRange_join 5 8 12 16
    FCP.BFSSFixed52Independent.Generated.P5R008.range_zero FCP.BFSSFixed52Independent.Generated.P5R012.range_zero

theorem global_plane5_range16_24 : ActiveBucketRange 5 16 24 :=
  activeBucketRange_join 5 16 20 24
    FCP.BFSSFixed52Independent.Generated.P5R016.range_zero FCP.BFSSFixed52Independent.Generated.P5R020.range_zero

theorem global_plane5_range24_32 : ActiveBucketRange 5 24 32 :=
  activeBucketRange_join 5 24 28 32
    FCP.BFSSFixed52Independent.Generated.P5R024.range_zero FCP.BFSSFixed52Independent.Generated.P5R028.range_zero

theorem global_plane5_range32_40 : ActiveBucketRange 5 32 40 :=
  activeBucketRange_join 5 32 36 40
    FCP.BFSSFixed52Independent.Generated.P5R032.range_zero FCP.BFSSFixed52Independent.Generated.P5R036.range_zero

theorem global_plane5_range40_48 : ActiveBucketRange 5 40 48 :=
  activeBucketRange_join 5 40 44 48
    FCP.BFSSFixed52Independent.Generated.P5R040.range_zero FCP.BFSSFixed52Independent.Generated.P5R044.range_zero

theorem global_plane5_range48_56 : ActiveBucketRange 5 48 56 :=
  activeBucketRange_join 5 48 52 56
    FCP.BFSSFixed52Independent.Generated.P5R048.range_zero FCP.BFSSFixed52Independent.Generated.P5R052.range_zero

theorem global_plane5_range56_64 : ActiveBucketRange 5 56 64 :=
  activeBucketRange_join 5 56 60 64
    FCP.BFSSFixed52Independent.Generated.P5R056.range_zero FCP.BFSSFixed52Independent.Generated.P5R060.range_zero

theorem global_plane5_range64_72 : ActiveBucketRange 5 64 72 :=
  activeBucketRange_join 5 64 68 72
    FCP.BFSSFixed52Independent.Generated.P5R064.range_zero FCP.BFSSFixed52Independent.Generated.P5R068.range_zero

theorem global_plane5_range72_80 : ActiveBucketRange 5 72 80 :=
  activeBucketRange_join 5 72 76 80
    FCP.BFSSFixed52Independent.Generated.P5R072.range_zero FCP.BFSSFixed52Independent.Generated.P5R076.range_zero

theorem global_plane5_range80_88 : ActiveBucketRange 5 80 88 :=
  activeBucketRange_join 5 80 84 88
    FCP.BFSSFixed52Independent.Generated.P5R080.range_zero FCP.BFSSFixed52Independent.Generated.P5R084.range_zero

theorem global_plane5_range88_96 : ActiveBucketRange 5 88 96 :=
  activeBucketRange_join 5 88 92 96
    FCP.BFSSFixed52Independent.Generated.P5R088.range_zero FCP.BFSSFixed52Independent.Generated.P5R092.range_zero

theorem global_plane5_range96_104 : ActiveBucketRange 5 96 104 :=
  activeBucketRange_join 5 96 100 104
    FCP.BFSSFixed52Independent.Generated.P5R096.range_zero FCP.BFSSFixed52Independent.Generated.P5R100.range_zero

theorem global_plane5_range104_112 : ActiveBucketRange 5 104 112 :=
  activeBucketRange_join 5 104 108 112
    FCP.BFSSFixed52Independent.Generated.P5R104.range_zero FCP.BFSSFixed52Independent.Generated.P5R108.range_zero

theorem global_plane5_range112_120 : ActiveBucketRange 5 112 120 :=
  activeBucketRange_join 5 112 116 120
    FCP.BFSSFixed52Independent.Generated.P5R112.range_zero FCP.BFSSFixed52Independent.Generated.P5R116.range_zero

theorem global_plane5_range120_128 : ActiveBucketRange 5 120 128 :=
  activeBucketRange_join 5 120 124 128
    FCP.BFSSFixed52Independent.Generated.P5R120.range_zero FCP.BFSSFixed52Independent.Generated.P5R124.range_zero

theorem global_plane5_range128_136 : ActiveBucketRange 5 128 136 :=
  activeBucketRange_join 5 128 132 136
    FCP.BFSSFixed52Independent.Generated.P5R128.range_zero FCP.BFSSFixed52Independent.Generated.P5R132.range_zero

theorem global_plane5_range136_144 : ActiveBucketRange 5 136 144 :=
  activeBucketRange_join 5 136 140 144
    FCP.BFSSFixed52Independent.Generated.P5R136.range_zero FCP.BFSSFixed52Independent.Generated.P5R140.range_zero

theorem global_plane5_range144_152 : ActiveBucketRange 5 144 152 :=
  activeBucketRange_join 5 144 148 152
    FCP.BFSSFixed52Independent.Generated.P5R144.range_zero FCP.BFSSFixed52Independent.Generated.P5R148.range_zero

theorem global_plane5_range152_160 : ActiveBucketRange 5 152 160 :=
  activeBucketRange_join 5 152 156 160
    FCP.BFSSFixed52Independent.Generated.P5R152.range_zero FCP.BFSSFixed52Independent.Generated.P5R156.range_zero

theorem global_plane5_range160_168 : ActiveBucketRange 5 160 168 :=
  activeBucketRange_join 5 160 164 168
    FCP.BFSSFixed52Independent.Generated.P5R160.range_zero FCP.BFSSFixed52Independent.Generated.P5R164.range_zero

theorem global_plane5_range168_176 : ActiveBucketRange 5 168 176 :=
  activeBucketRange_join 5 168 172 176
    FCP.BFSSFixed52Independent.Generated.P5R168.range_zero FCP.BFSSFixed52Independent.Generated.P5R172.range_zero

theorem global_plane5_range176_184 : ActiveBucketRange 5 176 184 :=
  activeBucketRange_join 5 176 180 184
    FCP.BFSSFixed52Independent.Generated.P5R176.range_zero FCP.BFSSFixed52Independent.Generated.P5R180.range_zero

theorem global_plane5_range184_192 : ActiveBucketRange 5 184 192 :=
  activeBucketRange_join 5 184 188 192
    FCP.BFSSFixed52Independent.Generated.P5R184.range_zero FCP.BFSSFixed52Independent.Generated.P5R188.range_zero

theorem global_plane5_range192_200 : ActiveBucketRange 5 192 200 :=
  activeBucketRange_join 5 192 196 200
    FCP.BFSSFixed52Independent.Generated.P5R192.range_zero FCP.BFSSFixed52Independent.Generated.P5R196.range_zero

theorem global_plane5_range200_208 : ActiveBucketRange 5 200 208 :=
  activeBucketRange_join 5 200 204 208
    FCP.BFSSFixed52Independent.Generated.P5R200.range_zero FCP.BFSSFixed52Independent.Generated.P5R204.range_zero

theorem global_plane5_range208_216 : ActiveBucketRange 5 208 216 :=
  activeBucketRange_join 5 208 212 216
    FCP.BFSSFixed52Independent.Generated.P5R208.range_zero FCP.BFSSFixed52Independent.Generated.P5R212.range_zero

theorem global_plane5_range216_224 : ActiveBucketRange 5 216 224 :=
  activeBucketRange_join 5 216 220 224
    FCP.BFSSFixed52Independent.Generated.P5R216.range_zero FCP.BFSSFixed52Independent.Generated.P5R220.range_zero

theorem global_plane5_range224_232 : ActiveBucketRange 5 224 232 :=
  activeBucketRange_join 5 224 228 232
    FCP.BFSSFixed52Independent.Generated.P5R224.range_zero FCP.BFSSFixed52Independent.Generated.P5R228.range_zero

theorem global_plane5_range232_240 : ActiveBucketRange 5 232 240 :=
  activeBucketRange_join 5 232 236 240
    FCP.BFSSFixed52Independent.Generated.P5R232.range_zero FCP.BFSSFixed52Independent.Generated.P5R236.range_zero

theorem global_plane5_range240_248 : ActiveBucketRange 5 240 248 :=
  activeBucketRange_join 5 240 244 248
    FCP.BFSSFixed52Independent.Generated.P5R240.range_zero FCP.BFSSFixed52Independent.Generated.P5R244.range_zero

theorem global_plane5_range248_256 : ActiveBucketRange 5 248 256 :=
  activeBucketRange_join 5 248 252 256
    FCP.BFSSFixed52Independent.Generated.P5R248.range_zero FCP.BFSSFixed52Independent.Generated.P5R252.range_zero

theorem global_plane5_range0_16 : ActiveBucketRange 5 0 16 :=
  activeBucketRange_join 5 0 8 16
    global_plane5_range0_8 global_plane5_range8_16

theorem global_plane5_range16_32 : ActiveBucketRange 5 16 32 :=
  activeBucketRange_join 5 16 24 32
    global_plane5_range16_24 global_plane5_range24_32

theorem global_plane5_range32_48 : ActiveBucketRange 5 32 48 :=
  activeBucketRange_join 5 32 40 48
    global_plane5_range32_40 global_plane5_range40_48

theorem global_plane5_range48_64 : ActiveBucketRange 5 48 64 :=
  activeBucketRange_join 5 48 56 64
    global_plane5_range48_56 global_plane5_range56_64

theorem global_plane5_range64_80 : ActiveBucketRange 5 64 80 :=
  activeBucketRange_join 5 64 72 80
    global_plane5_range64_72 global_plane5_range72_80

theorem global_plane5_range80_96 : ActiveBucketRange 5 80 96 :=
  activeBucketRange_join 5 80 88 96
    global_plane5_range80_88 global_plane5_range88_96

theorem global_plane5_range96_112 : ActiveBucketRange 5 96 112 :=
  activeBucketRange_join 5 96 104 112
    global_plane5_range96_104 global_plane5_range104_112

theorem global_plane5_range112_128 : ActiveBucketRange 5 112 128 :=
  activeBucketRange_join 5 112 120 128
    global_plane5_range112_120 global_plane5_range120_128

theorem global_plane5_range128_144 : ActiveBucketRange 5 128 144 :=
  activeBucketRange_join 5 128 136 144
    global_plane5_range128_136 global_plane5_range136_144

theorem global_plane5_range144_160 : ActiveBucketRange 5 144 160 :=
  activeBucketRange_join 5 144 152 160
    global_plane5_range144_152 global_plane5_range152_160

theorem global_plane5_range160_176 : ActiveBucketRange 5 160 176 :=
  activeBucketRange_join 5 160 168 176
    global_plane5_range160_168 global_plane5_range168_176

theorem global_plane5_range176_192 : ActiveBucketRange 5 176 192 :=
  activeBucketRange_join 5 176 184 192
    global_plane5_range176_184 global_plane5_range184_192

theorem global_plane5_range192_208 : ActiveBucketRange 5 192 208 :=
  activeBucketRange_join 5 192 200 208
    global_plane5_range192_200 global_plane5_range200_208

theorem global_plane5_range208_224 : ActiveBucketRange 5 208 224 :=
  activeBucketRange_join 5 208 216 224
    global_plane5_range208_216 global_plane5_range216_224

theorem global_plane5_range224_240 : ActiveBucketRange 5 224 240 :=
  activeBucketRange_join 5 224 232 240
    global_plane5_range224_232 global_plane5_range232_240

theorem global_plane5_range240_256 : ActiveBucketRange 5 240 256 :=
  activeBucketRange_join 5 240 248 256
    global_plane5_range240_248 global_plane5_range248_256

theorem global_plane5_range0_32 : ActiveBucketRange 5 0 32 :=
  activeBucketRange_join 5 0 16 32
    global_plane5_range0_16 global_plane5_range16_32

theorem global_plane5_range32_64 : ActiveBucketRange 5 32 64 :=
  activeBucketRange_join 5 32 48 64
    global_plane5_range32_48 global_plane5_range48_64

theorem global_plane5_range64_96 : ActiveBucketRange 5 64 96 :=
  activeBucketRange_join 5 64 80 96
    global_plane5_range64_80 global_plane5_range80_96

theorem global_plane5_range96_128 : ActiveBucketRange 5 96 128 :=
  activeBucketRange_join 5 96 112 128
    global_plane5_range96_112 global_plane5_range112_128

theorem global_plane5_range128_160 : ActiveBucketRange 5 128 160 :=
  activeBucketRange_join 5 128 144 160
    global_plane5_range128_144 global_plane5_range144_160

theorem global_plane5_range160_192 : ActiveBucketRange 5 160 192 :=
  activeBucketRange_join 5 160 176 192
    global_plane5_range160_176 global_plane5_range176_192

theorem global_plane5_range192_224 : ActiveBucketRange 5 192 224 :=
  activeBucketRange_join 5 192 208 224
    global_plane5_range192_208 global_plane5_range208_224

theorem global_plane5_range224_256 : ActiveBucketRange 5 224 256 :=
  activeBucketRange_join 5 224 240 256
    global_plane5_range224_240 global_plane5_range240_256

theorem global_plane5_range0_64 : ActiveBucketRange 5 0 64 :=
  activeBucketRange_join 5 0 32 64
    global_plane5_range0_32 global_plane5_range32_64

theorem global_plane5_range64_128 : ActiveBucketRange 5 64 128 :=
  activeBucketRange_join 5 64 96 128
    global_plane5_range64_96 global_plane5_range96_128

theorem global_plane5_range128_192 : ActiveBucketRange 5 128 192 :=
  activeBucketRange_join 5 128 160 192
    global_plane5_range128_160 global_plane5_range160_192

theorem global_plane5_range192_256 : ActiveBucketRange 5 192 256 :=
  activeBucketRange_join 5 192 224 256
    global_plane5_range192_224 global_plane5_range224_256

theorem global_plane5_range0_128 : ActiveBucketRange 5 0 128 :=
  activeBucketRange_join 5 0 64 128
    global_plane5_range0_64 global_plane5_range64_128

theorem global_plane5_range128_256 : ActiveBucketRange 5 128 256 :=
  activeBucketRange_join 5 128 192 256
    global_plane5_range128_192 global_plane5_range192_256

theorem global_plane5_range0_256 : ActiveBucketRange 5 0 256 :=
  activeBucketRange_join 5 0 128 256
    global_plane5_range0_128 global_plane5_range128_256

#print axioms global_plane5_range0_256

end
end FCP.BFSSFixed52Independent
